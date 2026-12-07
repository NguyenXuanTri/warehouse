#!/usr/bin/env python3
"""Bot Telegram quản lý kho theo vị trí thùng, ghi thẳng lên Google Sheet."""
import hashlib
import os
import re
import secrets
import time
import unicodedata
from datetime import datetime, timedelta, timezone
from pathlib import Path

import requests

GIO_VN = timezone(timedelta(hours=7))
# Đúng tiêu đề trong sheet kho. Bot tự tìm trang có đủ các cột này.
COT_KHO = ["Số lượng", "Mã linh kiện / Mã chip", "Tên thiết bị", "Tình trạng", "Hình ảnh", "Vị trí", "Thuộc nhóm"]
TRANG_PHU = {
    "LichSu": ["Thời gian", "Telegram ID", "Người", "Vị trí", "Mã chip", "Tên thiết bị", "Loại", "Số lượng", "Tồn sau"],
    "NguoiDung": ["Telegram ID", "Tên", "Quyền"],
}
LOAI = {"L": "Lấy", "T": "Trả", "N": "Nhập"}
SO_NUT_TOI_DA = 60
HET_HAN_GIAY = 300
HUONG_DAN = (
    "Gõ vị trí (ví dụ PL1), tên hoặc mã chip (ví dụ HX711).\n"
    "/nhom để xem theo nhóm, /huy để bỏ thao tác, /id để xem Telegram ID."
)


class LoiKho(Exception):
    """Lỗi có thể hiện nguyên văn cho người dùng; chưa có gì được ghi."""


def bo_dau(s):
    s = unicodedata.normalize("NFD", str(s).strip().lower().replace("đ", "d"))
    return " ".join("".join(c for c in s if not unicodedata.combining(c)).split())


def gon(s):
    """Bỏ dấu cách và gạch, để 'mpu6050' khớp 'MPU-6050'."""
    return re.sub(r"[\s\-_./]", "", bo_dau(s))


def chuan_ma(s):
    return "".join(str(s).split()).upper()


def chuoi(v):
    if isinstance(v, float) and v.is_integer():
        v = int(v)
    return str(v).strip()


def ma_bam(*phan):
    goc = "|".join(unicodedata.normalize("NFC", p.strip()).casefold() for p in phan)
    return hashlib.sha1(goc.encode()).hexdigest()[:12]


def so_nguyen(v, mac_dinh):
    """Ô trống trả về mac_dinh; ô không phải số nguyên >= 0 thì báo lỗi."""
    if v is None or str(v).strip() == "":
        return mac_dinh
    if isinstance(v, float) and v.is_integer():
        v = int(v)
    if re.fullmatch(r"[0-9]+", str(v).strip()):
        return int(str(v).strip())
    raise LoiKho(f"Ô số trong Sheet đang là '{v}', cần là số nguyên không âm. Nhờ thủ kho sửa.")


def hien_so(v):
    s = chuoi(v)
    return s if s else "?"


def ten_day_du(lk):
    return f"{lk['chip']} {lk['ten']}" if lk["chip"] else lk["ten"]


class Kho:
    def __init__(self, bang_tinh, dong_ho=time.monotonic):
        self.bang_tinh = bang_tinh
        self.dong_ho = dong_ho
        self.trang = {}
        self.nho = {}

    def khoi_tao(self):
        """Tìm trang kho, tạo LichSu và NguoiDung nếu thiếu. Không đổi dữ liệu có sẵn."""
        co_san = {ws.title: ws for ws in self.bang_tinh.worksheets()}
        can = {bo_dau(c) for c in COT_KHO}
        ung_vien = [ws for ten, ws in co_san.items()
                    if ten not in TRANG_PHU and can <= {bo_dau(h) for h in ws.row_values(1)}]
        if len(ung_vien) > 1:
            ung_vien = [ws for ws in ung_vien if ws.title == "LinhKien"] or ung_vien
        if len(ung_vien) != 1:
            raise LoiKho(
                f"Cần đúng một trang có các cột: {', '.join(COT_KHO)}. "
                f"Đang thấy {len(ung_vien)} trang như vậy."
            )
        self.trang["Kho"] = ung_vien[0]
        for ten, cot in TRANG_PHU.items():
            ws = co_san.get(ten) or self.bang_tinh.add_worksheet(title=ten, rows=1000, cols=len(cot))
            dau = ws.get_all_values(value_render_option="UNFORMATTED_VALUE")[:1]
            if not dau or not any(dau[0]):
                ws.append_row(cot)
            self.trang[ten] = ws

    def _doc(self, trang, cot_can):
        gia_tri = self.trang[trang].get_all_values(value_render_option="UNFORMATTED_VALUE")
        dau = [bo_dau(h) for h in (gia_tri[0] if gia_tri else [])]
        thieu = [c for c in cot_can if bo_dau(c) not in dau]
        if thieu:
            raise LoiKho(f"Trang {self.trang[trang].title} thiếu cột: {', '.join(thieu)}")
        vi_tri = {c: dau.index(bo_dau(c)) for c in cot_can}
        dong = [
            {c: (d[i] if i < len(d) else "") for c, i in vi_tri.items()} for d in gia_tri[1:]
        ]
        return dong, vi_tri

    def _nho_tam(self, ten, giay, ham):
        cu = self.nho.get(ten)
        if cu and self.dong_ho() - cu[0] < giay:
            return cu[1]
        moi = ham()
        self.nho[ten] = (self.dong_ho(), moi)
        return moi

    def _doc_linh_kien(self):
        dong, vi_tri = self._doc("Kho", COT_KHO)
        ds = []
        for so_dong, d in enumerate(dong, start=2):
            ten = chuoi(d["Tên thiết bị"])
            if not ten:
                continue
            ma, chip = chuan_ma(chuoi(d["Vị trí"])), chuoi(d["Mã linh kiện / Mã chip"])
            ds.append({
                "dong": so_dong, "ma": ma, "chip": chip, "ten": ten, "ton": d["Số lượng"],
                "tinh_trang": chuoi(d["Tình trạng"]), "anh": chuoi(d["Hình ảnh"]),
                "nhom": chuoi(d["Thuộc nhóm"]), "khoa": ma_bam(ma, chip, ten),
            })
        return ds, vi_tri

    def linh_kien(self):
        # Nhớ tạm để không vượt giới hạn số lần đọc của Google.
        return self._nho_tam("lk", 10, lambda: self._doc_linh_kien()[0])

    def nguoi_dung(self):
        def doc():
            ket_qua = {}
            for d in self._doc("NguoiDung", TRANG_PHU["NguoiDung"])[0]:
                ma = str(d["Telegram ID"]).strip().removesuffix(".0")
                if ma.isdigit():
                    quyen = bo_dau(d["Quyền"]).replace(" ", "")
                    ket_qua[int(ma)] = {"ten": str(d["Tên"]), "thu_kho": quyen == "thukho"}
            return ket_qua

        return self._nho_tam("nd", 60, doc)

    def ghi(self, ma_nguoi, ten_nguoi, khoa, loai, so_luong):
        """Sửa tồn và thêm lịch sử trong một lần batchUpdate: cùng thành công hoặc cùng không."""
        ds, vi_tri = self._doc_linh_kien()  # luôn đọc mới trước khi ghi
        trung = [x for x in ds if x["khoa"] == khoa]
        if not trung:
            raise LoiKho("Không còn thấy linh kiện này trong Sheet. Hãy tìm lại.")
        lk = trung[0]
        if len(trung) > 1:
            cac_dong = ", ".join(str(x["dong"]) for x in trung)
            raise LoiKho(f"Các dòng {cac_dong} giống nhau (vị trí, mã chip, tên). Nhờ thủ kho gộp lại.")
        ton = so_nguyen(lk["ton"], None)
        if ton is None and loai == "L":
            raise LoiKho("Linh kiện này chưa ghi số lượng. Nhờ thủ kho điền trước.")
        ton = ton or 0
        con = ton - so_luong if loai == "L" else ton + so_luong
        if con < 0:
            raise LoiKho(f"Chỉ còn {ton}, không lấy được {so_luong}.")

        def o(v):
            kieu = "numberValue" if isinstance(v, int) else "stringValue"
            return {"userEnteredValue": {kieu: v}}

        lich_su = [
            datetime.now(GIO_VN).strftime("%Y-%m-%d %H:%M:%S"), str(ma_nguoi), ten_nguoi,
            lk["ma"], lk["chip"], lk["ten"], LOAI[loai], so_luong, con,
        ]
        # Thứ tự cột lấy theo tiêu đề thật của trang LichSu.
        dau = [str(h).strip() for h in self.trang["LichSu"].row_values(1)]
        thieu = [c for c in TRANG_PHU["LichSu"] if c not in dau]
        if thieu:
            raise LoiKho(f"Trang LichSu thiếu cột: {', '.join(thieu)}")
        dong_moi = [o("")] * len(dau)
        for ten_cot, v in zip(TRANG_PHU["LichSu"], lich_su):
            dong_moi[dau.index(ten_cot)] = o(v)

        self.bang_tinh.batch_update({"requests": [
            {"updateCells": {
                "start": {"sheetId": self.trang["Kho"].id, "rowIndex": lk["dong"] - 1,
                          "columnIndex": vi_tri["Số lượng"]},
                "rows": [{"values": [o(con)]}],
                "fields": "userEnteredValue",
            }},
            {"appendCells": {
                "sheetId": self.trang["LichSu"].id,
                "rows": [{"values": dong_moi}],
                "fields": "userEnteredValue",
            }},
        ]})
        self.nho.pop("lk", None)
        return lk, con


class Bot:
    def __init__(self, kho, api, dong_ho=time.monotonic):
        self.kho, self.api, self.dong_ho = kho, api, dong_ho
        self.cho_so_luong = {}  # người dùng -> (loại, khóa, lúc)
        self.cho_xac_nhan = {}  # mã một lần -> (người dùng, loại, khóa, số lượng, lúc)

    def noi(self, chat, chu, nut=None):
        tham_so = {"chat_id": chat, "text": chu[:4000]}
        if nut:
            tham_so["reply_markup"] = {"inline_keyboard": nut}
        self.api("sendMessage", **tham_so)

    @staticmethod
    def nut(chu, du_lieu):
        return {"text": chu, "callback_data": du_lieu}

    def xu_ly(self, cap_nhat):
        if "callback_query" in cap_nhat:
            q = cap_nhat["callback_query"]
            self.api("answerCallbackQuery", callback_query_id=q["id"])
            chat, nguoi, chu = q["message"]["chat"], q["from"], q.get("data", "")
            ham = self.bam_nut
        elif "message" in cap_nhat:
            m = cap_nhat["message"]
            chat, nguoi, chu = m["chat"], m["from"], m.get("text", "").strip()
            ham = self.tin_nhan
        else:
            return
        if chat["type"] != "private":
            return
        chat, ma_nguoi = chat["id"], nguoi["id"]
        try:
            if chu == "/id":
                return self.noi(chat, f"Telegram ID của bạn: {ma_nguoi}")
            ho_so = self.kho.nguoi_dung().get(ma_nguoi)
            if not ho_so:
                return self.noi(chat, f"Bạn chưa được cấp quyền. Gửi thủ kho Telegram ID này: {ma_nguoi}")
            ho_so = dict(ho_so, ten=ho_so["ten"] or nguoi.get("first_name", ""))
            ham(chat, ma_nguoi, ho_so, chu)
        except LoiKho as e:
            self.noi(chat, str(e))

    def tin_nhan(self, chat, ma_nguoi, ho_so, chu):
        if chu == "/huy":
            self.cho_so_luong.pop(ma_nguoi, None)
            self.cho_xac_nhan = {k: v for k, v in self.cho_xac_nhan.items() if v[0] != ma_nguoi}
            return self.noi(chat, "Đã hủy.")
        if not chu:
            return self.noi(chat, "Chưa đọc được ảnh. Hãy gõ vị trí, tên hoặc mã chip.")
        if chu == "/nhom":
            self.cho_so_luong.pop(ma_nguoi, None)
            return self.cac_nhom(chat)
        if chu.startswith("/"):
            return self.noi(chat, HUONG_DAN)
        cho = self.cho_so_luong.get(ma_nguoi)
        if cho and re.fullmatch(r"[0-9]{1,6}", chu):
            return self.hoi_xac_nhan(chat, ma_nguoi, cho, int(chu))
        self.cho_so_luong.pop(ma_nguoi, None)
        self.tim(chat, ho_so, chu)

    def cac_nhom(self, chat):
        dem = {}
        for x in self.kho.linh_kien():
            if x["nhom"]:
                dem[x["nhom"]] = dem.get(x["nhom"], 0) + 1
        if not dem:
            return self.noi(chat, "Sheet chưa có nhóm nào.")
        self.noi(chat, "Chọn nhóm:",
                 [[self.nut(f"{ten} ({n})", f"g:{ma_bam(ten)}")] for ten, n in sorted(dem.items())])

    @staticmethod
    def loc(ds, chu):
        tu, q = bo_dau(chu).split(), gon(chu)

        def van(x):
            return bo_dau(f"{x['chip']} {x['ten']}")

        # Khớp đầu từ (10k không lẫn 110k), hoặc khớp khi bỏ gạch và dấu cách.
        thay = [x for x in ds
                if all(any(w.startswith(t) for w in van(x).split()) for t in tu)
                or (len(q) >= 4 and (q in gon(x["chip"]) or q in gon(x["ten"])))]
        thay = thay or [x for x in ds if all(t in van(x) for t in tu)]
        return thay or [x for x in ds if all(t in bo_dau(x["nhom"]) for t in tu)]

    def tim(self, chat, ho_so, chu):
        ds = self.kho.linh_kien()
        trong_thung = [x for x in ds if x["ma"] and x["ma"] == chuan_ma(chu)]
        if trong_thung:
            return self.liet_ke(chat, f"Thùng {chuan_ma(chu)} có {len(trong_thung)} loại:", trong_thung)
        thay = self.loc(ds, chu)
        if not thay:
            return self.noi(chat, "Không tìm thấy. Thử từ khóa ngắn hơn, hoặc /nhom.")
        if len(thay) == 1:
            return self.the(chat, ho_so, thay[0])
        self.liet_ke(chat, f"Tìm thấy {len(thay)} kết quả:", thay)

    def liet_ke(self, chat, tieu_de, ds):
        nut = [[self.nut(f"{x['ma'] or '?'} ({hien_so(x['ton'])}) {ten_day_du(x)}", f"i:{x['khoa']}")]
               for x in ds[:SO_NUT_TOI_DA]]
        if len(ds) > SO_NUT_TOI_DA:
            tieu_de += f"\n(Hiện {SO_NUT_TOI_DA}/{len(ds)}, gõ tên để lọc.)"
        self.noi(chat, tieu_de + "\nMỗi nút: vị trí (số còn) tên", nut)

    def tim_theo_khoa(self, khoa):
        for x in self.kho.linh_kien():
            if x["khoa"] == khoa:
                return x
        raise LoiKho("Không còn thấy linh kiện này trong Sheet. Hãy tìm lại.")

    def the(self, chat, ho_so, lk):
        ton = so_nguyen(lk["ton"], None)
        dong = [lk["ten"]]
        if lk["chip"]:
            dong.append(f"Mã chip: {lk['chip']}")
        dong.append(f"Vị trí: {lk['ma'] or 'chưa ghi'}")
        dong.append(f"Còn: {'chưa ghi số lượng' if ton is None else ton}")
        if lk["tinh_trang"]:
            dong.append(f"Tình trạng: {lk['tinh_trang']}")
        if lk["nhom"]:
            dong.append(f"Nhóm: {lk['nhom']}")
        chu = "\n".join(dong)
        hang = [self.nut("Lấy", f"a:L:{lk['khoa']}"), self.nut("Trả", f"a:T:{lk['khoa']}")]
        if ho_so["thu_kho"]:
            hang.append(self.nut("Nhập", f"a:N:{lk['khoa']}"))
        if lk["anh"].startswith("http"):
            try:
                self.api("sendPhoto", chat_id=chat, photo=lk["anh"], caption=chu[:1024],
                         reply_markup={"inline_keyboard": [hang]})
                return
            except RuntimeError as e:  # Telegram không tải được ảnh từ trang đó
                print("Không gửi được ảnh:", e)
                chu += f"\nẢnh: {lk['anh']}"
        self.noi(chat, chu, [hang])

    def hoi_xac_nhan(self, chat, ma_nguoi, cho, so_luong):
        loai, khoa, luc = cho
        if self.dong_ho() - luc > HET_HAN_GIAY:
            self.cho_so_luong.pop(ma_nguoi, None)
            raise LoiKho("Thao tác đã quá 5 phút. Hãy tìm lại.")
        if so_luong <= 0:
            raise LoiKho("Số lượng phải lớn hơn 0.")
        lk = self.tim_theo_khoa(khoa)
        self.cho_so_luong.pop(ma_nguoi, None)
        ma_mot_lan = secrets.token_hex(8)
        self.cho_xac_nhan[ma_mot_lan] = (ma_nguoi, loai, khoa, so_luong, self.dong_ho())
        chu = f"{LOAI[loai]} {so_luong} x {ten_day_du(lk)}, vị trí {lk['ma'] or 'chưa ghi'}?"
        if lk["tinh_trang"]:
            chu += f"\nLưu ý tình trạng: {lk['tinh_trang']}"
        self.noi(chat, chu,
                 [[self.nut("Xác nhận", f"ok:{ma_mot_lan}"), self.nut("Hủy", f"no:{ma_mot_lan}")]])

    def bam_nut(self, chat, ma_nguoi, ho_so, du_lieu):
        lenh, _, phan_con = du_lieu.partition(":")
        if lenh == "i":
            return self.the(chat, ho_so, self.tim_theo_khoa(phan_con))
        if lenh == "g":
            ds = [x for x in self.kho.linh_kien() if x["nhom"] and ma_bam(x["nhom"]) == phan_con]
            if not ds:
                raise LoiKho("Không còn thấy nhóm này. Gõ /nhom lại.")
            return self.liet_ke(chat, f"{ds[0]['nhom']}:", ds)
        if lenh == "a":
            loai, _, khoa = phan_con.partition(":")
            if loai not in LOAI:
                return
            if loai == "N" and not ho_so["thu_kho"]:
                raise LoiKho("Chỉ thủ kho được nhập hàng.")
            lk = self.tim_theo_khoa(khoa)
            self.cho_so_luong[ma_nguoi] = (loai, khoa, self.dong_ho())
            return self.noi(chat, f"Gõ số lượng cần {LOAI[loai].lower()}: {ten_day_du(lk)}.")
        if lenh in ("ok", "no"):
            cho = self.cho_xac_nhan.get(phan_con)
            if not cho or cho[0] != ma_nguoi:
                raise LoiKho("Yêu cầu này đã xử lý hoặc hết hạn.")
            del self.cho_xac_nhan[phan_con]  # xóa trước khi ghi: bấm hai lần không trừ hai lần
            if lenh == "no":
                return self.noi(chat, "Đã hủy.")
            _, loai, khoa, so_luong, luc = cho
            if self.dong_ho() - luc > HET_HAN_GIAY:
                raise LoiKho("Yêu cầu này đã xử lý hoặc hết hạn.")
            if loai == "N" and not ho_so["thu_kho"]:
                raise LoiKho("Chỉ thủ kho được nhập hàng.")
            try:
                lk, con = self.kho.ghi(ma_nguoi, ho_so["ten"], khoa, loai, so_luong)
            except LoiKho:
                raise
            except Exception as e:
                print("Lỗi ghi Sheet:", type(e).__name__, e)
                raise LoiKho("Có lỗi khi ghi Google Sheet. Xem trang LichSu trước khi làm lại.")
            self.noi(chat, f"Đã {LOAI[loai].lower()} {so_luong} x {ten_day_du(lk)}. Còn {con}.")
            if loai == "L" and con == 0:
                self.bao_het(lk, ho_so["ten"])

    def bao_het(self, lk, nguoi_lay):
        for ma, ho_so in self.kho.nguoi_dung().items():
            if ho_so["thu_kho"]:
                try:
                    self.noi(ma, f"Đã hết: {ten_day_du(lk)}, vị trí {lk['ma'] or 'chưa ghi'}. "
                                 f"Người lấy cuối: {nguoi_lay}.")
                except Exception as e:
                    print("Không báo được cho thủ kho:", ma, e)


def tao_api(token):
    def api(phuong_thuc, **tham_so):
        try:
            r = requests.post(f"https://api.telegram.org/bot{token}/{phuong_thuc}",
                              json=tham_so, timeout=45)
            kq = r.json()
        except (requests.RequestException, ValueError) as e:
            # Không in nguyên lỗi vì địa chỉ có chứa token.
            raise RuntimeError(f"Không gọi được Telegram ({type(e).__name__})") from None
        if not kq.get("ok"):
            raise RuntimeError(f"Telegram từ chối {phuong_thuc}: {kq.get('description')}")
        return kq["result"]

    return api


def doc_cau_hinh():
    tep = Path(__file__).with_name("cau_hinh.env")
    cau_hinh = {}
    if tep.exists():
        for dong in tep.read_text(encoding="utf-8-sig").splitlines():
            if "=" in dong and not dong.lstrip().startswith("#"):
                k, v = dong.split("=", 1)
                cau_hinh[k.strip()] = v.strip()
    for k in ("TELEGRAM_TOKEN", "SHEET_ID", "GOOGLE_KEY_FILE"):
        cau_hinh[k] = os.environ.get(k) or cau_hinh.get(k)
        if not cau_hinh[k]:
            raise SystemExit(f"Thiếu {k} trong cau_hinh.env")
    return cau_hinh


def main():
    import gspread

    ch = doc_cau_hinh()
    tep_khoa = Path(__file__).parent / ch["GOOGLE_KEY_FILE"]
    kho = Kho(gspread.service_account(filename=str(tep_khoa)).open_by_key(ch["SHEET_ID"]))
    try:
        kho.khoi_tao()
    except LoiKho as e:
        raise SystemExit(str(e))
    print("Đang dùng trang:", kho.trang["Kho"].title)
    api = tao_api(ch["TELEGRAM_TOKEN"])
    bot = Bot(kho, api)
    print("Bot đang chạy. Nhấn Ctrl+C để dừng.")
    tiep = None
    while True:
        try:
            cac_cap_nhat = api("getUpdates", offset=tiep, timeout=30,
                               allowed_updates=["message", "callback_query"])
        except RuntimeError as e:
            print(e)
            time.sleep(5)
            continue
        for cap_nhat in cac_cap_nhat:
            tiep = cap_nhat["update_id"] + 1
            try:
                bot.xu_ly(cap_nhat)
            except Exception as e:  # một lỗi không được làm dừng bot
                print("Lỗi xử lý:", type(e).__name__, e)
                goc = cap_nhat.get("message") or cap_nhat.get("callback_query", {}).get("message")
                if goc:
                    try:
                        bot.noi(goc["chat"]["id"], "Có lỗi, thử lại sau một phút.")
                    except RuntimeError as loi_gui:
                        print(loi_gui)


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        print("\nĐã dừng.")