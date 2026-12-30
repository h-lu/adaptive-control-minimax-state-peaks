module

public import PeakReview.Proofs.Edge16S104S005.Part00013

/-! Terminal root 16. The kernel checks every transition on 165,624 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_14 2634 1354) (Block.part data6_15 0 2801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 2634 1354 (by decide +kernel)) (Block.ok.part holds6_15 0 2801 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_13 2365 1622) (Block.part data6_14 0 2634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 2365 1622 (by decide +kernel)) (Block.ok.part holds6_14 0 2634 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_12 2117 1870) (Block.part data6_13 0 2365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 2117 1870 (by decide +kernel)) (Block.ok.part holds6_13 0 2365 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_11 1737 2251) (Block.part data6_12 0 2117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 1737 2251 (by decide +kernel)) (Block.ok.part holds6_12 0 2117 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_10 1417 2570) (Block.part data6_11 0 1737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 1417 2570 (by decide +kernel)) (Block.ok.part holds6_11 0 1737 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_9 1139 2849) (Block.part data6_10 0 1417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 1139 2849 (by decide +kernel)) (Block.ok.part holds6_10 0 1417 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_8 962 3025) (Block.part data6_9 0 1139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 962 3025 (by decide +kernel)) (Block.ok.part holds6_9 0 1139 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_7 773 3215) (Block.part data6_8 0 962))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 773 3215 (by decide +kernel)) (Block.ok.part holds6_8 0 962 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 688 3299) (Block.part data6_7 0 773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 688 3299 (by decide +kernel)) (Block.ok.part holds6_7 0 773 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 554 3433) (Block.part data6_6 0 688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 554 3433 (by decide +kernel)) (Block.ok.part holds6_6 0 688 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 457 3531) (Block.part data6_5 0 554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 457 3531 (by decide +kernel)) (Block.ok.part holds6_5 0 554 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 320 3667) (Block.part data6_4 0 457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 320 3667 (by decide +kernel)) (Block.ok.part holds6_4 0 457 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 218 3770) (Block.part data6_3 0 320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 218 3770 (by decide +kernel)) (Block.ok.part holds6_3 0 320 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 126 3861) (Block.part data6_2 0 218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 126 3861 (by decide +kernel)) (Block.ok.part holds6_2 0 218 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 126 (by decide +kernel)))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_21 3432 588) data5_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 3432 588 (by decide +kernel)) holds5_22)

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_20 2960 1060) (Block.part data5_21 0 3432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 2960 1060 (by decide +kernel)) (Block.ok.part holds5_21 0 3432 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_19 2558 1462) (Block.part data5_20 0 2960))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 2558 1462 (by decide +kernel)) (Block.ok.part holds5_20 0 2960 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_18 2139 1881) (Block.part data5_19 0 2558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 2139 1881 (by decide +kernel)) (Block.ok.part holds5_19 0 2558 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_17 1594 2427) (Block.part data5_18 0 2139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 1594 2427 (by decide +kernel)) (Block.ok.part holds5_18 0 2139 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_16 969 3051) (Block.part data5_17 0 1594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 969 3051 (by decide +kernel)) (Block.ok.part holds5_17 0 1594 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_15 427 3593) (Block.part data5_16 0 969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 427 3593 (by decide +kernel)) (Block.ok.part holds5_16 0 969 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_13 3907 113) (Block.add data5_14 (Block.part data5_15 0 427)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 3907 113 (by decide +kernel)) (Block.ok.add holds5_14 (Block.ok.part holds5_15 0 427 (by decide +kernel))))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_12 3527 493) (Block.part data5_13 0 3907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 3527 493 (by decide +kernel)) (Block.ok.part holds5_13 0 3907 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_11 2857 1164) (Block.part data5_12 0 3527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 2857 1164 (by decide +kernel)) (Block.ok.part holds5_12 0 3527 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_10 2167 1853) (Block.part data5_11 0 2857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 2167 1853 (by decide +kernel)) (Block.ok.part holds5_11 0 2857 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 1329 2691) (Block.part data5_10 0 2167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 1329 2691 (by decide +kernel)) (Block.ok.part holds5_10 0 2167 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 483 3537) (Block.part data5_9 0 1329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 483 3537 (by decide +kernel)) (Block.ok.part holds5_9 0 1329 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_6 3814 206) (Block.add data5_7 (Block.part data5_8 0 483)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 3814 206 (by decide +kernel)) (Block.ok.add holds5_7 (Block.ok.part holds5_8 0 483 (by decide +kernel))))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_5 3154 867) (Block.part data5_6 0 3814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3154 867 (by decide +kernel)) (Block.ok.part holds5_6 0 3814 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 2487 1533) (Block.part data5_5 0 3154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2487 1533 (by decide +kernel)) (Block.ok.part holds5_5 0 3154 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 1732 2288) (Block.part data5_4 0 2487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1732 2288 (by decide +kernel)) (Block.ok.part holds5_4 0 2487 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 1094 2926) (Block.part data5_3 0 1732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1094 2926 (by decide +kernel)) (Block.ok.part holds5_3 0 1732 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 514 3506) (Block.part data5_2 0 1094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 514 3506 (by decide +kernel)) (Block.ok.part holds5_2 0 1094 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 514 (by decide +kernel)))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_18 3197 683) data4_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 3197 683 (by decide +kernel)) holds4_19)

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_17 2492 1388) (Block.part data4_18 0 3197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 2492 1388 (by decide +kernel)) (Block.ok.part holds4_18 0 3197 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_16 1904 1976) (Block.part data4_17 0 2492))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 1904 1976 (by decide +kernel)) (Block.ok.part holds4_17 0 2492 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_15 1256 2624) (Block.part data4_16 0 1904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 1256 2624 (by decide +kernel)) (Block.ok.part holds4_16 0 1904 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_14 617 3263) (Block.part data4_15 0 1256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 617 3263 (by decide +kernel)) (Block.ok.part holds4_15 0 1256 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_13 34 3846) (Block.part data4_14 0 617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 34 3846 (by decide +kernel)) (Block.ok.part holds4_14 0 617 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_11 3255 625) (Block.add data4_12 (Block.part data4_13 0 34)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 3255 625 (by decide +kernel)) (Block.ok.add holds4_12 (Block.ok.part holds4_13 0 34 (by decide +kernel))))
