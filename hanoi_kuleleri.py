"""
CENG 511 - Python ile Yapay Zekâ | Proje Ödevi
Problem 3: Hanoi Kuleleri Problemi (Towers of Hanoi)

Problem bir durum uzayı arama problemi olarak modellenir ve A* (A-yıldız)
bilgili arama algoritmasıyla çözülür:
    * Durum        : Her diskin hangi kulede olduğunu gösteren demet
                     (örn. 5 disk için (0,0,0,0,0) -> tüm diskler Kule1'de).
                     Bir kuledeki disklerin sırası kurallar gereği tektir
                     (büyük altta, küçük üstte), bu yüzden demet yeterlidir.
    * Başlangıç    : Tüm diskler Kule1'de
    * Hedef        : Tüm diskler Kule3'te (başlangıçtaki sırayla)
    * Eylemler     : Bir kulenin en üstteki diskini, boş olan ya da en üst
                     diski kendisinden büyük olan başka bir kuleye taşımak
    * Yol maliyeti : Her hamle 1 birim

A*, f(n) = g(n) + h(n) değerine göre düğüm açar. Kullanılan sezgisel
fonksiyonlar kabul edilebilirdir (admissible), bu nedenle bulunan çözüm
en az hamleli (optimal) çözümdür:
    h0 : 0 (sezgisel yok -> Tek Biçimli Maliyet Araması / UCS)
    h1 : Hedef kulede olmayan disk sayısı
    h2 : Hedef kulede olmayan en büyük disk k ise 2^(k-1)   [varsayılan]

Kullanım:
    python hanoi_kuleleri.py                    -> 5 disk, A* (h2)
    python hanoi_kuleleri.py --detay            -> her hamleden sonra kuleleri çiz
    python hanoi_kuleleri.py --sezgisel h1
    python hanoi_kuleleri.py --karsilastir      -> h0 / h1 / h2 karşılaştırması

Gereksinim: Yalnızca Python 3 standart kütüphanesi (ek paket gerekmez).
"""

import argparse
import heapq
import itertools
import string
import sys
import time

KULE_SAYISI = 3
KULE_ADLARI = ["Kule1", "Kule2", "Kule3"]
BASLANGIC_KULESI = 0
HEDEF_KULESI = 2


def disk_adi(i):
    """0 -> DiskA (en küçük), 1 -> DiskB, ..."""
    return "Disk" + string.ascii_uppercase[i]


# ---------------------------------------------------------------------------
# Problem tanımı (durum uzayı)
# ---------------------------------------------------------------------------
class HanoiProblemi:
    def __init__(self, disk_sayisi=5):
        self.n = disk_sayisi
        self.baslangic = tuple([BASLANGIC_KULESI] * disk_sayisi)
        self.hedef = tuple([HEDEF_KULESI] * disk_sayisi)

    def hedef_mi(self, durum):
        return durum == self.hedef

    @staticmethod
    def ust_diskler(durum):
        """Her kulenin en üstteki (en küçük) diskini döndürür; boşsa None."""
        ust = [None] * KULE_SAYISI
        for disk, kule in enumerate(durum):     # diskler küçükten büyüğe
            if ust[kule] is None:
                ust[kule] = disk
        return ust

    def eylemler(self, durum):
        """Kurallara uygun tüm (disk, kaynak, hedef) hamlelerini üretir."""
        ust = self.ust_diskler(durum)
        for kaynak in range(KULE_SAYISI):
            disk = ust[kaynak]
            if disk is None:
                continue
            for hedef in range(KULE_SAYISI):
                # Kural: büyük disk küçük diskin üzerine konamaz
                if hedef != kaynak and (ust[hedef] is None or ust[hedef] > disk):
                    yield disk, kaynak, hedef

    @staticmethod
    def sonuc(durum, eylem):
        disk, _, hedef = eylem
        yeni = list(durum)
        yeni[disk] = hedef
        return tuple(yeni)


# ---------------------------------------------------------------------------
# Sezgisel fonksiyonlar (hepsi kabul edilebilir)
# ---------------------------------------------------------------------------
def h0(durum):
    return 0


def h1(durum):
    # Hedefte olmayan her disk en az bir kez hareket etmek zorundadır.
    return sum(1 for kule in durum if kule != HEDEF_KULESI)


def h2(durum):
    # k: hedef kulede olmayan en büyük disk (1'den numaralı). Bu disk hedefe
    # son kez konduğunda kendisinden küçük k-1 diskin tamamı üçüncü kulede
    # olmalıdır; ardından bu k-1 diskli kulenin hedefe taşınması en az
    # 2^(k-1) - 1 hamle ister. Toplam alt sınır: 1 + 2^(k-1) - 1 = 2^(k-1).
    for disk in range(len(durum) - 1, -1, -1):
        if durum[disk] != HEDEF_KULESI:
            return 2 ** disk            # disk indeksi 0'dan başladığı için
    return 0


SEZGISELLER = {
    "h0": (h0, "h0 = 0 (UCS)"),
    "h1": (h1, "h1 = hedefte olmayan disk sayısı"),
    "h2": (h2, "h2 = 2^(k-1), k: hedefte olmayan en büyük disk"),
}


# ---------------------------------------------------------------------------
# A* arama algoritması
# ---------------------------------------------------------------------------
def a_yildiz(problem, h):
    """A* graf araması. Çözüm yolunu (eylem listesi) ve istatistikleri döndürür.

    Her durum için bilinen en iyi g değeri tutulur; daha iyi bir yol
    bulunduğunda durum yeniden kuyruğa eklenir. Böylece sezgisel yalnızca
    kabul edilebilir (tutarlı olmasa bile) olduğunda da optimallik korunur.
    """
    sayac = itertools.count()               # eşit f değerlerinde FIFO sırası
    baslangic = problem.baslangic
    sinir = [(h(baslangic), next(sayac), 0, baslangic)]   # (f, sıra, g, durum)
    en_iyi_g = {baslangic: 0}
    ebeveyn = {baslangic: (None, None)}     # durum -> (önceki durum, eylem)
    acilan = 0

    while sinir:
        _, _, g, durum = heapq.heappop(sinir)
        if g > en_iyi_g[durum]:             # eskimiş kayıt, atla
            continue
        if problem.hedef_mi(durum):
            yol = []
            while ebeveyn[durum][0] is not None:
                onceki, eylem = ebeveyn[durum]
                yol.append(eylem)
                durum = onceki
            yol.reverse()
            return yol, {"acilan": acilan, "uretilen": len(en_iyi_g)}
        acilan += 1
        for eylem in problem.eylemler(durum):
            cocuk = problem.sonuc(durum, eylem)
            yeni_g = g + 1
            if yeni_g < en_iyi_g.get(cocuk, float("inf")):
                en_iyi_g[cocuk] = yeni_g
                ebeveyn[cocuk] = (durum, eylem)
                heapq.heappush(sinir, (yeni_g + h(cocuk), next(sayac), yeni_g, cocuk))
    return None, {"acilan": acilan, "uretilen": len(en_iyi_g)}


# ---------------------------------------------------------------------------
# Görselleştirme ve doğrulama
# ---------------------------------------------------------------------------
def kuleleri_ciz(durum, n):
    """Kuleleri yan yana ASCII olarak çizer."""
    kuleler = [[] for _ in range(KULE_SAYISI)]
    for disk in range(n - 1, -1, -1):           # büyükten küçüğe (alttan üste)
        kuleler[durum[disk]].append(disk)
    genislik = 2 * n + 1
    satirlar = []
    for seviye in range(n - 1, -1, -1):
        parcalar = []
        for kule in kuleler:
            if seviye < len(kule):
                d = kule[seviye]
                govde = "=" * d + string.ascii_uppercase[d] + "=" * d
                parcalar.append(govde.center(genislik))
            else:
                parcalar.append("|".center(genislik))
        satirlar.append("  ".join(parcalar))
    satirlar.append("  ".join("-" * genislik for _ in range(KULE_SAYISI)))
    satirlar.append("  ".join(ad.center(genislik) for ad in KULE_ADLARI))
    return "\n".join(satirlar)


def cozumu_dogrula(problem, yol):
    """Çözümü baştan simüle ederek her hamlenin kurala uygun olduğunu kontrol eder."""
    durum = problem.baslangic
    for eylem in yol:
        if eylem not in set(problem.eylemler(durum)):
            return False
        durum = problem.sonuc(durum, eylem)
    return problem.hedef_mi(durum)


def karsilastir(problem):
    print("\nSezgisel karşılaştırması (%d disk):" % problem.n)
    print("%-48s %7s %9s %10s" % ("Sezgisel", "Hamle", "Açılan", "Süre (ms)"))
    for anahtar, (h, aciklama) in SEZGISELLER.items():
        t = time.perf_counter()
        yol, ist = a_yildiz(problem, h)
        sure = (time.perf_counter() - t) * 1000
        print("%-48s %7d %9d %10.2f" % (aciklama, len(yol), ist["acilan"], sure))


# ---------------------------------------------------------------------------
# Ana program
# ---------------------------------------------------------------------------
def main():
    # Windows konsolunda "→" ve Türkçe karakterlerin doğru görünmesi için
    yeniden_ayarla = getattr(sys.stdout, "reconfigure", None)
    if yeniden_ayarla is not None:
        yeniden_ayarla(encoding="utf-8")

    ayrac = argparse.ArgumentParser(description="Hanoi Kuleleri (A* ile çözüm)")
    ayrac.add_argument("--disk", type=int, default=5,
                       help="disk sayısı (ödevde 5; 1-10 arası)")
    ayrac.add_argument("--sezgisel", choices=list(SEZGISELLER), default="h2",
                       help="A* sezgisel fonksiyonu (varsayılan: h2)")
    ayrac.add_argument("--detay", action="store_true",
                       help="her hamleden sonra kulelerin durumunu çiz")
    ayrac.add_argument("--karsilastir", action="store_true",
                       help="h0, h1 ve h2 sezgisellerini karşılaştır")
    args = ayrac.parse_args()
    if not 1 <= args.disk <= 10:
        sys.exit("Disk sayısı 1 ile 10 arasında olmalıdır.")

    problem = HanoiProblemi(args.disk)
    h, h_aciklama = SEZGISELLER[args.sezgisel]

    print("=" * 60)
    print(" HANOİ KULELERİ  (%d disk, 3 kule)" % problem.n)
    print("=" * 60)
    print("Yöntem: A* araması | Sezgisel: %s" % args.sezgisel)
    print("  " + h_aciklama)
    print("\nBaşlangıç durumu:")
    print(kuleleri_ciz(problem.baslangic, problem.n))
    print()

    t = time.perf_counter()
    yol, ist = a_yildiz(problem, h)
    sure = time.perf_counter() - t
    if yol is None:
        sys.exit("Çözüm bulunamadı.")
    assert cozumu_dogrula(problem, yol), "Hata: çözüm kurallara uymuyor!"

    durum = problem.baslangic
    for i, (disk, kaynak, hedef) in enumerate(yol, start=1):
        print("Hamle %d: %s: %s → %s" % (i, disk_adi(disk),
                                         KULE_ADLARI[kaynak], KULE_ADLARI[hedef]))
        durum = problem.sonuc(durum, (disk, kaynak, hedef))
        if args.detay:
            print(kuleleri_ciz(durum, problem.n) + "\n")

    print("Toplam Hamle Sayısı: %d" % len(yol))
    print("\nHedef durumu:")
    print(kuleleri_ciz(durum, problem.n))
    print("-" * 60)
    print("Doğrulama: Tüm hamleler kurallara uygun, hedefe ulaşıldı.")
    print("Teorik en az hamle (2^n - 1): %d" % (2 ** problem.n - 1))
    print("A* açılan düğüm: %d | Farklı durum: %d | Süre: %.4f sn"
          % (ist["acilan"], ist["uretilen"], sure))

    if args.karsilastir:
        karsilastir(problem)


if __name__ == "__main__":
    main()
