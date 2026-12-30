module

public import PeakReview.Proofs.Edge16S104S009.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,310 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_21 748 3280) (Block.part data7_22 0 782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 748 3280 (by decide +kernel)) (Block.ok.part holds7_22 0 782 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_20 532 3495) (Block.part data7_21 0 748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 532 3495 (by decide +kernel)) (Block.ok.part holds7_21 0 748 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_19 459 3568) (Block.part data7_20 0 532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 459 3568 (by decide +kernel)) (Block.ok.part holds7_20 0 532 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_18 634 3394) (Block.part data7_19 0 459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 634 3394 (by decide +kernel)) (Block.ok.part holds7_19 0 459 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_17 844 3183) (Block.part data7_18 0 634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 844 3183 (by decide +kernel)) (Block.ok.part holds7_18 0 634 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_16 1069 2959) (Block.part data7_17 0 844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 1069 2959 (by decide +kernel)) (Block.ok.part holds7_17 0 844 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_15 1231 2796) (Block.part data7_16 0 1069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 1231 2796 (by decide +kernel)) (Block.ok.part holds7_16 0 1069 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_14 1394 2633) (Block.part data7_15 0 1231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 1394 2633 (by decide +kernel)) (Block.ok.part holds7_15 0 1231 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_13 1482 2546) (Block.part data7_14 0 1394))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 1482 2546 (by decide +kernel)) (Block.ok.part holds7_14 0 1394 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_12 1678 2349) (Block.part data7_13 0 1482))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 1678 2349 (by decide +kernel)) (Block.ok.part holds7_13 0 1482 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_11 1806 2221) (Block.part data7_12 0 1678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 1806 2221 (by decide +kernel)) (Block.ok.part holds7_12 0 1678 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_10 1867 2161) (Block.part data7_11 0 1806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 1867 2161 (by decide +kernel)) (Block.ok.part holds7_11 0 1806 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_9 1984 2043) (Block.part data7_10 0 1867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 1984 2043 (by decide +kernel)) (Block.ok.part holds7_10 0 1867 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_8 2177 1851) (Block.part data7_9 0 1984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2177 1851 (by decide +kernel)) (Block.ok.part holds7_9 0 1984 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_7 2402 1625) (Block.part data7_8 0 2177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 2402 1625 (by decide +kernel)) (Block.ok.part holds7_8 0 2177 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_6 2711 1316) (Block.part data7_7 0 2402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2711 1316 (by decide +kernel)) (Block.ok.part holds7_7 0 2402 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_5 2910 1118) (Block.part data7_6 0 2711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2910 1118 (by decide +kernel)) (Block.ok.part holds7_6 0 2711 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_4 3163 864) (Block.part data7_5 0 2910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3163 864 (by decide +kernel)) (Block.ok.part holds7_5 0 2910 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 3400 627) (Block.part data7_4 0 3163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3400 627 (by decide +kernel)) (Block.ok.part holds7_4 0 3163 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 3612 416) (Block.part data7_3 0 3400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3612 416 (by decide +kernel)) (Block.ok.part holds7_3 0 3400 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 3816 211) (Block.part data7_2 0 3612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3816 211 (by decide +kernel)) (Block.ok.part holds7_2 0 3612 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3993 34) (Block.part data7_1 0 3816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3993 34 (by decide +kernel)) (Block.ok.part holds7_1 0 3816 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3993)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3993 (by decide +kernel))

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_26 3323 626) data6_27)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_26 3323 626 (by decide +kernel)) holds6_27)

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_25 2773 1176) (Block.part data6_26 0 3323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 2773 1176 (by decide +kernel)) (Block.ok.part holds6_26 0 3323 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_24 2043 1906) (Block.part data6_25 0 2773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 2043 1906 (by decide +kernel)) (Block.ok.part holds6_25 0 2773 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_23 1323 2626) (Block.part data6_24 0 2043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 1323 2626 (by decide +kernel)) (Block.ok.part holds6_24 0 2043 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_22 615 3334) (Block.part data6_23 0 1323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 615 3334 (by decide +kernel)) (Block.ok.part holds6_23 0 1323 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_20 3772 177) (Block.add data6_21 (Block.part data6_22 0 615)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 3772 177 (by decide +kernel)) (Block.ok.add holds6_21 (Block.ok.part holds6_22 0 615 (by decide +kernel))))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_19 2856 1093) (Block.part data6_20 0 3772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 2856 1093 (by decide +kernel)) (Block.ok.part holds6_20 0 3772 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_18 2179 1770) (Block.part data6_19 0 2856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 2179 1770 (by decide +kernel)) (Block.ok.part holds6_19 0 2856 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_17 1702 2247) (Block.part data6_18 0 2179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 1702 2247 (by decide +kernel)) (Block.ok.part holds6_18 0 2179 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_16 1224 2725) (Block.part data6_17 0 1702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 1224 2725 (by decide +kernel)) (Block.ok.part holds6_17 0 1702 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_15 557 3392) (Block.part data6_16 0 1224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 557 3392 (by decide +kernel)) (Block.ok.part holds6_16 0 1224 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_13 3762 188) (Block.add data6_14 (Block.part data6_15 0 557)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 3762 188 (by decide +kernel)) (Block.ok.add holds6_14 (Block.ok.part holds6_15 0 557 (by decide +kernel))))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_12 2998 951) (Block.part data6_13 0 3762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 2998 951 (by decide +kernel)) (Block.ok.part holds6_13 0 3762 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_11 2204 1745) (Block.part data6_12 0 2998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 2204 1745 (by decide +kernel)) (Block.ok.part holds6_12 0 2998 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_10 1292 2657) (Block.part data6_11 0 2204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 1292 2657 (by decide +kernel)) (Block.ok.part holds6_11 0 2204 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_9 445 3504) (Block.part data6_10 0 1292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 445 3504 (by decide +kernel)) (Block.ok.part holds6_10 0 1292 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_7 3657 292) (Block.add data6_8 (Block.part data6_9 0 445)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 3657 292 (by decide +kernel)) (Block.ok.add holds6_8 (Block.ok.part holds6_9 0 445 (by decide +kernel))))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 2976 973) (Block.part data6_7 0 3657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2976 973 (by decide +kernel)) (Block.ok.part holds6_7 0 3657 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 2402 1547) (Block.part data6_6 0 2976))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2402 1547 (by decide +kernel)) (Block.ok.part holds6_6 0 2976 (by decide +kernel)))
