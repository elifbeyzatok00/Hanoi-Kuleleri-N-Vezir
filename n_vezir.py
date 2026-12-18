"""
CENG 511 - Python ile Yapay Zekâ | Proje Ödevi
Problem 1: N-Vezir Problemi

Problem bir Kısıt Sağlama Problemi (Constraint Satisfaction Problem, CSP)
olarak modellenir:
    * Değişkenler : Her satır için bir değişken (Q0, Q1, ..., Q(N-1))
    * Alanlar     : Vezirin o satırda yerleşebileceği sütunlar {0, ..., N-1}
    * Kısıtlar    : İki vezir aynı sütunda veya aynı çaprazda olamaz.
                    (Her satıra tek vezir konduğu için satır kısıtı modelde
                    kendiliğinden sağlanır.)

Kullanılan yapay zekâ yöntemleri:
    1) Geri izlemeli arama (Backtracking Search) + sezgiseller
         - MRV  (Minimum Remaining Values) : en az seçeneği kalan satır seçilir
         - LCV  (Least Constraining Value) : diğer satırları en az kısıtlayan
                                             sütun önce denenir
         - İleri Kontrol (Forward Checking): her atamadan sonra diğer
                                             satırların alanları budanır
       Bu yöntem tamdır (complete): çözüm yoksa bunu kanıtlar (N = 2, 3).
    2) Min-Conflicts yerel arama (büyük N değerleri için)

Kullanım:
    python n_vezir.py                 -> N değeri kullanıcıdan istenir
    python n_vezir.py 8               -> N = 8 için çözer
    python n_vezir.py 500 --yontem minconflicts --tohum 42

Gereksinim: Yalnızca Python 3 standart kütüphanesi (ek paket gerekmez).
"""

import argparse
import random
import sys
import time

# Geri izlemeli aramanın önerilen üst sınırı. Daha büyük N için
# (yöntem "otomatik" ise) Min-Conflicts yerel aramasına geçilir.
CSP_UST_SINIR = 100
# Tahtanın karakterlerle çizileceği en büyük N değeri.
CIZIM_UST_SINIR = 40


# ---------------------------------------------------------------------------
# Yardımcı fonksiyonlar
# ---------------------------------------------------------------------------
def cozum_gecerli_mi(sutunlar):
    """Bir çözümün (satır -> sütun listesi) tüm kısıtları sağladığını doğrular."""
    n = len(sutunlar)
    if sorted(sutunlar) != list(range(n)):              # her sütunda tek vezir
        return False
    capraz1 = {r + c for r, c in enumerate(sutunlar)}   # sağ üst - sol alt
    capraz2 = {r - c for r, c in enumerate(sutunlar)}   # sol üst - sağ alt
    return len(capraz1) == n and len(capraz2) == n


def tahtayi_ciz(sutunlar):
    """Çözümü ödevdeki örnekte olduğu gibi 'q' ve '-' karakterleriyle çizer."""
    n = len(sutunlar)
    return "\n".join(
        " ".join("q" if sutunlar[r] == c else "-" for c in range(n))
        for r in range(n))


# ---------------------------------------------------------------------------
# Yöntem 1: Geri izlemeli arama + MRV + LCV + İleri Kontrol (CSP)
# ---------------------------------------------------------------------------
class NVezirCSP:
    def __init__(self, n):
        self.n = n
        # Her satırın (değişkenin) alanı: o an için hâlâ geçerli sütunlar
        self.alanlar = [set(range(n)) for _ in range(n)]
        self.atama = {}                 # satır -> sütun
        self.dugum_sayisi = 0           # yapılan atama denemesi sayısı
        self.geri_donus_sayisi = 0      # geri izleme (backtrack) sayısı

    # -- MRV: en az geçerli değeri kalan atanmamış satırı seç ----------------
    def degisken_sec(self):
        atanmamis = (r for r in range(self.n) if r not in self.atama)
        # Eşitlikte tahtanın ortasına yakın satır seçilir (derece sezgiseline
        # benzer: ortadaki satırlar diğer satırları daha çok kısıtlar).
        return min(atanmamis,
                   key=lambda r: (len(self.alanlar[r]), abs(r - (self.n - 1) / 2)))

    # -- LCV: diğer satırların alanlarından en az değer silen sütunu önce dene -
    def degerleri_sirala(self, satir):
        def elenen_sayisi(sutun):
            toplam = 0
            for r in range(self.n):
                if r in self.atama or r == satir:
                    continue
                d = abs(r - satir)
                alan = self.alanlar[r]
                toplam += (sutun in alan) + (sutun + d in alan) + (sutun - d in alan)
            return toplam
        return sorted(self.alanlar[satir], key=lambda c: (elenen_sayisi(c), c))

    # -- İleri Kontrol: atamayla çelişen değerleri diğer alanlardan sil -------
    def ileri_kontrol(self, satir, sutun):
        silinenler = []                 # geri almak için (satır, sütun) çiftleri
        for r in range(self.n):
            if r in self.atama:
                continue
            d = abs(r - satir)
            for c in (sutun, sutun + d, sutun - d):
                if c in self.alanlar[r]:
                    self.alanlar[r].remove(c)
                    silinenler.append((r, c))
            if not self.alanlar[r]:     # alan boşaldı -> bu dal başarısız
                return False, silinenler
        return True, silinenler

    def geri_al(self, silinenler):
        for r, c in silinenler:
            self.alanlar[r].add(c)

    # -- Özyinelemeli geri izlemeli arama -------------------------------------
    def geri_izle(self):
        if len(self.atama) == self.n:   # hedef testi: tüm satırlar atandı
            return True
        satir = self.degisken_sec()
        for sutun in self.degerleri_sirala(satir):
            self.dugum_sayisi += 1
            self.atama[satir] = sutun
            eski_alan = self.alanlar[satir]
            self.alanlar[satir] = {sutun}
            basarili, silinenler = self.ileri_kontrol(satir, sutun)
            if basarili and self.geri_izle():
                return True
            # Başarısız: değişiklikleri geri al ve sıradaki değeri dene
            self.geri_al(silinenler)
            self.alanlar[satir] = eski_alan
            del self.atama[satir]
            self.geri_donus_sayisi += 1
        return False

    def coz(self):
        """Çözüm bulunursa satır->sütun listesi, bulunamazsa None döndürür."""
        sys.setrecursionlimit(max(1000, self.n * 4 + 100))
        if self.geri_izle():
            return [self.atama[r] for r in range(self.n)]
        return None


# ---------------------------------------------------------------------------
# Yöntem 2: Min-Conflicts yerel arama
# ---------------------------------------------------------------------------
def min_conflicts(n, maks_adim=None, maks_yeniden_baslatma=50, rng=None):
    """Min-Conflicts sezgiseliyle yerel arama (Russell & Norvig, Bölüm 6.4).

    Her satırda bir vezir olacak şekilde başlanır; her adımda çatışma içeren
    rastgele bir satır seçilir ve vezir, çatışma sayısını en aza indiren
    sütuna taşınır. Yöntem tam değildir; N = 2, 3 için çözüm olmadığını
    kanıtlayamaz, bu nedenle o durumlar geri izlemeli aramaya bırakılır.
    """
    rng = rng or random.Random()
    maks_adim = maks_adim or max(1000, 50 * n)
    istatistik = {"adim": 0, "yeniden_baslatma": 0}

    for _ in range(maks_yeniden_baslatma):
        sutun_say = [0] * n
        capraz1 = [0] * (2 * n - 1)     # r + c
        capraz2 = [0] * (2 * n - 1)     # r - c + n - 1
        sutunlar = [0] * n

        def catisma(r, c):
            return sutun_say[c] + capraz1[r + c] + capraz2[r - c + n - 1]

        def ekle(r, c, deger):
            sutun_say[c] += deger
            capraz1[r + c] += deger
            capraz2[r - c + n - 1] += deger

        # Açgözlü başlangıç: her satıra en az çatışma yaratan sütunu koy
        for r in range(n):
            puanlar = [catisma(r, c) for c in range(n)]
            en_iyi = min(puanlar)
            c = rng.choice([i for i, p in enumerate(puanlar) if p == en_iyi])
            sutunlar[r] = c
            ekle(r, c, 1)

        for _ in range(maks_adim):
            # Vezirin kendisi 3 sayaçta sayıldığı için > 3 ise çatışma vardır
            catismali = [r for r in range(n) if catisma(r, sutunlar[r]) > 3]
            if not catismali:
                return sutunlar, istatistik
            istatistik["adim"] += 1
            r = rng.choice(catismali)
            ekle(r, sutunlar[r], -1)
            puanlar = [catisma(r, c) for c in range(n)]
            en_iyi = min(puanlar)
            c = rng.choice([i for i, p in enumerate(puanlar) if p == en_iyi])
            sutunlar[r] = c
            ekle(r, c, 1)
        istatistik["yeniden_baslatma"] += 1
    return None, istatistik


# ---------------------------------------------------------------------------
# Ana program
# ---------------------------------------------------------------------------
def n_degerini_al(arguman):
    if arguman is not None:
        return arguman
    while True:
        try:
            n = int(input("Tahtanın boyutunu (N) giriniz: ").strip())
            if n >= 1:
                return n
            print("Lütfen 1 veya daha büyük bir tam sayı giriniz.")
        except ValueError:
            print("Geçersiz giriş! Lütfen bir tam sayı giriniz.")
        except EOFError:
            sys.exit("Giriş alınamadı.")


def main():
    # Windows konsolunda Türkçe karakterlerin doğru görünmesi için
    yeniden_ayarla = getattr(sys.stdout, "reconfigure", None)
    if yeniden_ayarla is not None:
        yeniden_ayarla(encoding="utf-8")

    ayrac = argparse.ArgumentParser(description="N-Vezir problemi (CSP ile çözüm)")
    ayrac.add_argument("n", nargs="?", type=int, help="tahta boyutu (N)")
    ayrac.add_argument("--yontem", choices=["otomatik", "csp", "minconflicts"],
                       default="otomatik",
                       help="otomatik: N<=%d için CSP, daha büyükte Min-Conflicts"
                            % CSP_UST_SINIR)
    ayrac.add_argument("--tohum", type=int, default=None,
                       help="Min-Conflicts için rastgelelik tohumu")
    args = ayrac.parse_args()

    n = n_degerini_al(args.n)
    if n < 1:
        sys.exit("N en az 1 olmalıdır.")

    yontem = args.yontem
    if yontem == "otomatik":
        yontem = "csp" if n <= CSP_UST_SINIR else "minconflicts"
    # Min-Conflicts çözümsüzlüğü kanıtlayamaz; küçük N her zaman CSP ile çözülür
    if yontem == "minconflicts" and n <= 3:
        yontem = "csp"

    print("=" * 60)
    print(" N-VEZİR PROBLEMİ  (N = %d)" % n)
    print("=" * 60)

    baslangic = time.perf_counter()
    if yontem == "csp":
        print("Yöntem: Geri izlemeli arama + MRV + LCV + İleri Kontrol (CSP)")
        cozucu = NVezirCSP(n)
        cozum = cozucu.coz()
        sure = time.perf_counter() - baslangic
        bilgi = "Denenen atama: %d | Geri dönüş: %d" % (
            cozucu.dugum_sayisi, cozucu.geri_donus_sayisi)
    else:
        print("Yöntem: Min-Conflicts yerel arama")
        cozum, ist = min_conflicts(n, rng=random.Random(args.tohum))
        sure = time.perf_counter() - baslangic
        bilgi = "İyileştirme adımı: %d | Yeniden başlatma: %d" % (
            ist["adim"], ist["yeniden_baslatma"])

    print("-" * 60)
    if cozum is None:
        if yontem == "csp":
            print("SONUÇ: N = %d için çözüm YOKTUR." % n)
            print("(Tüm arama uzayı tarandı; kısıtları sağlayan yerleşim yok.)")
        else:
            print("SONUÇ: Min-Conflicts belirlenen adım sınırında çözüm bulamadı.")
            print("Farklı bir tohum ile veya --yontem csp ile tekrar deneyiniz.")
    else:
        assert cozum_gecerli_mi(cozum), "Hata: bulunan çözüm kısıtları sağlamıyor!"
        print("SONUÇ: Çözüm bulundu.\n")
        if n <= CIZIM_UST_SINIR:
            print(tahtayi_ciz(cozum))
        else:
            print("(Tahta çok büyük olduğu için çizilmedi.)")
        if n <= 20:
            print("\nVezir konumları (satır, sütun):")
            print(", ".join("(%d,%d)" % (r + 1, c + 1) for r, c in enumerate(cozum)))
        print("Doğrulama: Tüm kısıtlar sağlanıyor.")
    print("-" * 60)
    print(bilgi)
    print("Geçen süre: %.4f saniye" % sure)


if __name__ == "__main__":
    main()
