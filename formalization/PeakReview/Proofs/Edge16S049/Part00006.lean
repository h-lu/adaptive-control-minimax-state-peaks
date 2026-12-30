module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S049.Data

/-! Terminal root 16. The kernel checks every transition on 165,330 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S049
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds31_0 : Block.ok 16 data31_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds30_0 : Block.ok 16 data30_0 :=
  Block.pass (b := data31_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds31_0

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := data30_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds30_0

theorem holds28_1 : Block.ok 16 data28_1 :=
  Block.pass (b := (Block.part data29_0 1103 625)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 1103 625 (by decide +kernel))

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 1103)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 1103 (by decide +kernel))

theorem holds27_3 : Block.ok 16 data27_3 :=
  Block.pass (b := (Block.part data28_1 1036 2213)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_1 1036 2213 (by decide +kernel))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_0 3079 170) (Block.part data28_1 0 1036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 3079 170 (by decide +kernel)) (Block.ok.part holds28_1 0 1036 (by decide +kernel)))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.part data28_0 1822 1257)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 1822 1257 (by decide +kernel))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 1822)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 1822 (by decide +kernel))

theorem holds26_6 : Block.ok 16 data26_6 :=
  Block.pass (b := (Block.part data27_3 373 3542)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_3 373 3542 (by decide +kernel))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_2 1791 2124) (Block.part data27_3 0 373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 1791 2124 (by decide +kernel)) (Block.ok.part holds27_3 0 373 (by decide +kernel)))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_1 3217 698) (Block.part data27_2 0 1791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 3217 698 (by decide +kernel)) (Block.ok.part holds27_2 0 1791 (by decide +kernel)))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.part data27_1 1292 1925)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_1 1292 1925 (by decide +kernel))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_0 3559 356) (Block.part data27_1 0 1292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 3559 356 (by decide +kernel)) (Block.ok.part holds27_1 0 1292 (by decide +kernel)))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.part data27_0 1710 1849)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 1710 1849 (by decide +kernel))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1710)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1710 (by decide +kernel))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.part data26_6 86 3936)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_6 86 3936 (by decide +kernel))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.add (Block.part data26_5 735 3287) (Block.part data26_6 0 86))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 735 3287 (by decide +kernel)) (Block.ok.part holds26_6 0 86 (by decide +kernel)))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_4 1761 2261) (Block.part data26_5 0 735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 1761 2261 (by decide +kernel)) (Block.ok.part holds26_5 0 735 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_3 2951 1071) (Block.part data26_4 0 1761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 2951 1071 (by decide +kernel)) (Block.ok.part holds26_4 0 1761 (by decide +kernel)))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.part data26_3 353 2598)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_3 353 2598 (by decide +kernel))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_2 1883 2139) (Block.part data26_3 0 353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 1883 2139 (by decide +kernel)) (Block.ok.part holds26_3 0 353 (by decide +kernel)))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_1 3553 469) (Block.part data26_2 0 1883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 3553 469 (by decide +kernel)) (Block.ok.part holds26_2 0 1883 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.part data26_1 1447 2106)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 1447 2106 (by decide +kernel))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_0 3392 629) (Block.part data26_1 0 1447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 3392 629 (by decide +kernel)) (Block.ok.part holds26_1 0 1447 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.part data26_0 1712 1680)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 1712 1680 (by decide +kernel))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1712)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1712 (by decide +kernel))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.part data25_10 394 3371)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_10 394 3371 (by decide +kernel))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_9 1048 2716) (Block.part data25_10 0 394))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 1048 2716 (by decide +kernel)) (Block.ok.part holds25_10 0 394 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_8 1818 1947) (Block.part data25_9 0 1048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 1818 1947 (by decide +kernel)) (Block.ok.part holds25_9 0 1048 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_7 2706 1058) (Block.part data25_8 0 1818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 2706 1058 (by decide +kernel)) (Block.ok.part holds25_8 0 1818 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_6 3499 266) (Block.part data25_7 0 2706))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 3499 266 (by decide +kernel)) (Block.ok.part holds25_7 0 2706 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.part data25_6 425 3074)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_6 425 3074 (by decide +kernel))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_5 996 2768) (Block.part data25_6 0 425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 996 2768 (by decide +kernel)) (Block.ok.part holds25_6 0 425 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_4 1474 2291) (Block.part data25_5 0 996))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 1474 2291 (by decide +kernel)) (Block.ok.part holds25_5 0 996 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_3 1868 1896) (Block.part data25_4 0 1474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 1868 1896 (by decide +kernel)) (Block.ok.part holds25_4 0 1474 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_2 2431 1334) (Block.part data25_3 0 1868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 2431 1334 (by decide +kernel)) (Block.ok.part holds25_3 0 1868 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_1 3221 543) (Block.part data25_2 0 2431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 3221 543 (by decide +kernel)) (Block.ok.part holds25_2 0 2431 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.part data25_1 558 2663)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_1 558 2663 (by decide +kernel))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 2005 1759) (Block.part data25_1 0 558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2005 1759 (by decide +kernel)) (Block.ok.part holds25_1 0 558 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 2005)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 2005 (by decide +kernel))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.part data24_13 736 3247)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_13 736 3247 (by decide +kernel))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_12 1303 2679) (Block.part data24_13 0 736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 1303 2679 (by decide +kernel)) (Block.ok.part holds24_13 0 736 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_11 1678 2304) (Block.part data24_12 0 1303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 1678 2304 (by decide +kernel)) (Block.ok.part holds24_12 0 1303 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_10 2103 1879) (Block.part data24_11 0 1678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 2103 1879 (by decide +kernel)) (Block.ok.part holds24_11 0 1678 (by decide +kernel)))
