module

public import PeakReview.Proofs.Edge16S110S010.Part00027

/-! Terminal root 16. The kernel checks every transition on 166,549 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_17 2953 1022) (Block.part data7_18 0 3279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 2953 1022 (by decide +kernel)) (Block.ok.part holds7_18 0 3279 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_16 2577 1398) (Block.part data7_17 0 2953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 2577 1398 (by decide +kernel)) (Block.ok.part holds7_17 0 2953 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_15 2278 1697) (Block.part data7_16 0 2577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 2278 1697 (by decide +kernel)) (Block.ok.part holds7_16 0 2577 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_14 1724 2251) (Block.part data7_15 0 2278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 1724 2251 (by decide +kernel)) (Block.ok.part holds7_15 0 2278 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_13 1366 2609) (Block.part data7_14 0 1724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 1366 2609 (by decide +kernel)) (Block.ok.part holds7_14 0 1724 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_12 882 3093) (Block.part data7_13 0 1366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 882 3093 (by decide +kernel)) (Block.ok.part holds7_13 0 1366 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_11 410 3565) (Block.part data7_12 0 882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 410 3565 (by decide +kernel)) (Block.ok.part holds7_12 0 882 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_9 3826 149) (Block.add data7_10 (Block.part data7_11 0 410)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 3826 149 (by decide +kernel)) (Block.ok.add holds7_10 (Block.ok.part holds7_11 0 410 (by decide +kernel))))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_8 3296 679) (Block.part data7_9 0 3826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 3296 679 (by decide +kernel)) (Block.ok.part holds7_9 0 3826 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_7 2840 1135) (Block.part data7_8 0 3296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 2840 1135 (by decide +kernel)) (Block.ok.part holds7_8 0 3296 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_6 2353 1622) (Block.part data7_7 0 2840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2353 1622 (by decide +kernel)) (Block.ok.part holds7_7 0 2840 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_5 2024 1951) (Block.part data7_6 0 2353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2024 1951 (by decide +kernel)) (Block.ok.part holds7_6 0 2353 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 1462 2513) (Block.part data7_5 0 2024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1462 2513 (by decide +kernel)) (Block.ok.part holds7_5 0 2024 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 1091 2884) (Block.part data7_4 0 1462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1091 2884 (by decide +kernel)) (Block.ok.part holds7_4 0 1462 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 769 3206) (Block.part data7_3 0 1091))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 769 3206 (by decide +kernel)) (Block.ok.part holds7_3 0 1091 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 407 3568) (Block.part data7_2 0 769))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 407 3568 (by decide +kernel)) (Block.ok.part holds7_2 0 769 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 407 (by decide +kernel)))

theorem holds5_29 : Block.ok 16 data5_29 :=
  Block.pass (b := (Block.add (Block.part data6_34 3290 733) data6_35)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_34 3290 733 (by decide +kernel)) holds6_35)

theorem holds5_28 : Block.ok 16 data5_28 :=
  Block.pass (b := (Block.add (Block.part data6_33 2486 1537) (Block.part data6_34 0 3290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_33 2486 1537 (by decide +kernel)) (Block.ok.part holds6_34 0 3290 (by decide +kernel)))

theorem holds5_27 : Block.ok 16 data5_27 :=
  Block.pass (b := (Block.add (Block.part data6_32 1710 2314) (Block.part data6_33 0 2486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_32 1710 2314 (by decide +kernel)) (Block.ok.part holds6_33 0 2486 (by decide +kernel)))

theorem holds5_26 : Block.ok 16 data5_26 :=
  Block.pass (b := (Block.add (Block.part data6_31 935 3088) (Block.part data6_32 0 1710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_31 935 3088 (by decide +kernel)) (Block.ok.part holds6_32 0 1710 (by decide +kernel)))

theorem holds5_25 : Block.ok 16 data5_25 :=
  Block.pass (b := (Block.add (Block.part data6_30 21 4002) (Block.part data6_31 0 935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_30 21 4002 (by decide +kernel)) (Block.ok.part holds6_31 0 935 (by decide +kernel)))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_28 3111 912) (Block.add data6_29 (Block.part data6_30 0 21)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_28 3111 912 (by decide +kernel)) (Block.ok.add holds6_29 (Block.ok.part holds6_30 0 21 (by decide +kernel))))

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_27 2274 1749) (Block.part data6_28 0 3111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_27 2274 1749 (by decide +kernel)) (Block.ok.part holds6_28 0 3111 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_26 1514 2510) (Block.part data6_27 0 2274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_26 1514 2510 (by decide +kernel)) (Block.ok.part holds6_27 0 2274 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_25 601 3422) (Block.part data6_26 0 1514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 601 3422 (by decide +kernel)) (Block.ok.part holds6_26 0 1514 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_23 3830 194) (Block.add data6_24 (Block.part data6_25 0 601)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 3830 194 (by decide +kernel)) (Block.ok.add holds6_24 (Block.ok.part holds6_25 0 601 (by decide +kernel))))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_22 3101 922) (Block.part data6_23 0 3830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 3101 922 (by decide +kernel)) (Block.ok.part holds6_23 0 3830 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_21 2309 1714) (Block.part data6_22 0 3101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 2309 1714 (by decide +kernel)) (Block.ok.part holds6_22 0 3101 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_20 1509 2515) (Block.part data6_21 0 2309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 1509 2515 (by decide +kernel)) (Block.ok.part holds6_21 0 2309 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_19 674 3349) (Block.part data6_20 0 1509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 674 3349 (by decide +kernel)) (Block.ok.part holds6_20 0 1509 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_17 3689 335) (Block.add data6_18 (Block.part data6_19 0 674)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 3689 335 (by decide +kernel)) (Block.ok.add holds6_18 (Block.ok.part holds6_19 0 674 (by decide +kernel))))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_16 2916 1107) (Block.part data6_17 0 3689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 2916 1107 (by decide +kernel)) (Block.ok.part holds6_17 0 3689 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_15 2156 1867) (Block.part data6_16 0 2916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 2156 1867 (by decide +kernel)) (Block.ok.part holds6_16 0 2916 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_14 1439 2585) (Block.part data6_15 0 2156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 1439 2585 (by decide +kernel)) (Block.ok.part holds6_15 0 2156 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_13 689 3334) (Block.part data6_14 0 1439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 689 3334 (by decide +kernel)) (Block.ok.part holds6_14 0 1439 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_12 117 3906) (Block.part data6_13 0 689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 117 3906 (by decide +kernel)) (Block.ok.part holds6_13 0 689 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_10 3455 568) (Block.add data6_11 (Block.part data6_12 0 117)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 3455 568 (by decide +kernel)) (Block.ok.add holds6_11 (Block.ok.part holds6_12 0 117 (by decide +kernel))))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_9 2680 1343) (Block.part data6_10 0 3455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 2680 1343 (by decide +kernel)) (Block.ok.part holds6_10 0 3455 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_8 1907 2117) (Block.part data6_9 0 2680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 1907 2117 (by decide +kernel)) (Block.ok.part holds6_9 0 2680 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_7 1165 2858) (Block.part data6_8 0 1907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 1165 2858 (by decide +kernel)) (Block.ok.part holds6_8 0 1907 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_6 309 3714) (Block.part data6_7 0 1165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 309 3714 (by decide +kernel)) (Block.ok.part holds6_7 0 1165 (by decide +kernel)))
