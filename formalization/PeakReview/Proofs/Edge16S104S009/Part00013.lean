module

public import PeakReview.Proofs.Edge16S104S009.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,262 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.part data9_6 926 2974)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 926 2974 (by decide +kernel))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_5 1874 2051) (Block.part data9_6 0 926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 1874 2051 (by decide +kernel)) (Block.ok.part holds9_6 0 926 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_4 2950 974) (Block.part data9_5 0 1874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2950 974 (by decide +kernel)) (Block.ok.part holds9_5 0 1874 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.part data9_4 91 2859)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 91 2859 (by decide +kernel))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 1317 2607) (Block.part data9_4 0 91))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1317 2607 (by decide +kernel)) (Block.ok.part holds9_4 0 91 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 2585 1339) (Block.part data9_3 0 1317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2585 1339 (by decide +kernel)) (Block.ok.part holds9_3 0 1317 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 3913 11) (Block.part data9_2 0 2585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 3913 11 (by decide +kernel)) (Block.ok.part holds9_2 0 2585 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_1 1390 2523)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 1390 2523 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2680 1244) (Block.part data9_1 0 1390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2680 1244 (by decide +kernel)) (Block.ok.part holds9_1 0 1390 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2680)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2680 (by decide +kernel))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.part data8_23 317 3661)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_23 317 3661 (by decide +kernel))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_22 772 3206) (Block.part data8_23 0 317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 772 3206 (by decide +kernel)) (Block.ok.part holds8_23 0 317 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_21 911 3067) (Block.part data8_22 0 772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 911 3067 (by decide +kernel)) (Block.ok.part holds8_22 0 772 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_20 1109 2868) (Block.part data8_21 0 911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 1109 2868 (by decide +kernel)) (Block.ok.part holds8_21 0 911 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_19 1570 2408) (Block.part data8_20 0 1109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 1570 2408 (by decide +kernel)) (Block.ok.part holds8_20 0 1109 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_18 1922 2056) (Block.part data8_19 0 1570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 1922 2056 (by decide +kernel)) (Block.ok.part holds8_19 0 1570 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_17 2330 1648) (Block.part data8_18 0 1922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 2330 1648 (by decide +kernel)) (Block.ok.part holds8_18 0 1922 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_16 2716 1261) (Block.part data8_17 0 2330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 2716 1261 (by decide +kernel)) (Block.ok.part holds8_17 0 2330 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_15 3160 818) (Block.part data8_16 0 2716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 3160 818 (by decide +kernel)) (Block.ok.part holds8_16 0 2716 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_14 3586 392) (Block.part data8_15 0 3160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 3586 392 (by decide +kernel)) (Block.ok.part holds8_15 0 3160 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.part data8_14 162 3424)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_14 162 3424 (by decide +kernel))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_13 699 3279) (Block.part data8_14 0 162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 699 3279 (by decide +kernel)) (Block.ok.part holds8_14 0 162 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_12 1254 2723) (Block.part data8_13 0 699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 1254 2723 (by decide +kernel)) (Block.ok.part holds8_13 0 699 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_11 1870 2108) (Block.part data8_12 0 1254))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 1870 2108 (by decide +kernel)) (Block.ok.part holds8_12 0 1254 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_10 2434 1544) (Block.part data8_11 0 1870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 2434 1544 (by decide +kernel)) (Block.ok.part holds8_11 0 1870 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_9 2872 1106) (Block.part data8_10 0 2434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 2872 1106 (by decide +kernel)) (Block.ok.part holds8_10 0 2434 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_8 3222 755) (Block.part data8_9 0 2872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 3222 755 (by decide +kernel)) (Block.ok.part holds8_9 0 2872 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_7 3402 576) (Block.part data8_8 0 3222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 3402 576 (by decide +kernel)) (Block.ok.part holds8_8 0 3222 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_6 3715 263) (Block.part data8_7 0 3402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 3715 263 (by decide +kernel)) (Block.ok.part holds8_7 0 3402 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.part data8_6 169 3546)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_6 169 3546 (by decide +kernel))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_5 751 3227) (Block.part data8_6 0 169))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 751 3227 (by decide +kernel)) (Block.ok.part holds8_6 0 169 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_4 1229 2748) (Block.part data8_5 0 751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1229 2748 (by decide +kernel)) (Block.ok.part holds8_5 0 751 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 1859 2119) (Block.part data8_4 0 1229))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 1859 2119 (by decide +kernel)) (Block.ok.part holds8_4 0 1229 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 2490 1488) (Block.part data8_3 0 1859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2490 1488 (by decide +kernel)) (Block.ok.part holds8_3 0 1859 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 2999 979) (Block.part data8_2 0 2490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2999 979 (by decide +kernel)) (Block.ok.part holds8_2 0 2490 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3476 501) (Block.part data8_1 0 2999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3476 501 (by decide +kernel)) (Block.ok.part holds8_1 0 2999 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3476)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3476 (by decide +kernel))

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.part data7_26 328 3700)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_26 328 3700 (by decide +kernel))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_25 516 3511) (Block.part data7_26 0 328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 516 3511 (by decide +kernel)) (Block.ok.part holds7_26 0 328 (by decide +kernel)))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_24 663 3365) (Block.part data7_25 0 516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 663 3365 (by decide +kernel)) (Block.ok.part holds7_25 0 516 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_23 795 3232) (Block.part data7_24 0 663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 795 3232 (by decide +kernel)) (Block.ok.part holds7_24 0 663 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_22 782 3245) (Block.part data7_23 0 795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 782 3245 (by decide +kernel)) (Block.ok.part holds7_23 0 795 (by decide +kernel)))
