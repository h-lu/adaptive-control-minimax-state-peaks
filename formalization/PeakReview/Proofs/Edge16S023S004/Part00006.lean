module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S023S004.Data

/-! Terminal root 16. The kernel checks every transition on 164,169 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_0 1544 429)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1544 429 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_0 1105 439)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1105 439 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_0 659 446)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 659 446 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 405 254)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 405 254 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 405)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 405 (by decide +kernel))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.part data5_4 1668 1605)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 1668 1605 (by decide +kernel))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.part data5_4 33 1635)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 33 1635 (by decide +kernel))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_3 1656 1616) (Block.part data5_4 0 33))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1656 1616 (by decide +kernel)) (Block.ok.part holds5_4 0 33 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.part data5_3 29 1627)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 29 1627 (by decide +kernel))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_2 1715 1558) (Block.part data5_3 0 29))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1715 1558 (by decide +kernel)) (Block.ok.part holds5_3 0 29 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_2 324 1391)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 324 1391 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_1 2217 1055) (Block.part data5_2 0 324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2217 1055 (by decide +kernel)) (Block.ok.part holds5_2 0 324 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_1 979 1238)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 979 1238 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_0 2928 344) (Block.part data5_1 0 979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2928 344 (by decide +kernel)) (Block.ok.part holds5_1 0 979 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 1514 1414)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1514 1414 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1514)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1514 (by decide +kernel))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.part data4_10 808 3200)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_10 808 3200 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_9 1642 2366) (Block.part data4_10 0 808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 1642 2366 (by decide +kernel)) (Block.ok.part holds4_10 0 808 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_8 2573 1434) (Block.part data4_9 0 1642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2573 1434 (by decide +kernel)) (Block.ok.part holds4_9 0 1642 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_7 3434 574) (Block.part data4_8 0 2573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 3434 574 (by decide +kernel)) (Block.ok.part holds4_8 0 2573 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.part data4_7 486 2948)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_7 486 2948 (by decide +kernel))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_6 1594 2414) (Block.part data4_7 0 486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1594 2414 (by decide +kernel)) (Block.ok.part holds4_7 0 486 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_5 2710 1297) (Block.part data4_6 0 1594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 2710 1297 (by decide +kernel)) (Block.ok.part holds4_6 0 1594 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_4 3808 200) (Block.part data4_5 0 2710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3808 200 (by decide +kernel)) (Block.ok.part holds4_5 0 2710 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.part data4_4 831 2977)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_4 831 2977 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_3 1947 2061) (Block.part data4_4 0 831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 1947 2061 (by decide +kernel)) (Block.ok.part holds4_4 0 831 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_2 3198 809) (Block.part data4_3 0 1947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3198 809 (by decide +kernel)) (Block.ok.part holds4_3 0 1947 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_2 488 2710)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 488 2710 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 1821 2187) (Block.part data4_2 0 488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1821 2187 (by decide +kernel)) (Block.ok.part holds4_2 0 488 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3009 998) (Block.part data4_1 0 1821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3009 998 (by decide +kernel)) (Block.ok.part holds4_1 0 1821 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3009)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3009 (by decide +kernel))

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.part data3_14 172 3771)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_14 172 3771 (by decide +kernel))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_13 225 3717) (Block.part data3_14 0 172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 225 3717 (by decide +kernel)) (Block.ok.part holds3_14 0 172 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_12 82 3860) (Block.part data3_13 0 225))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 82 3860 (by decide +kernel)) (Block.ok.part holds3_13 0 225 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_10 3869 73) (Block.add data3_11 (Block.part data3_12 0 82)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 3869 73 (by decide +kernel)) (Block.ok.add holds3_11 (Block.ok.part holds3_12 0 82 (by decide +kernel))))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_9 3787 155) (Block.part data3_10 0 3869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 3787 155 (by decide +kernel)) (Block.ok.part holds3_10 0 3869 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_8 3741 202) (Block.part data3_9 0 3787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3741 202 (by decide +kernel)) (Block.ok.part holds3_9 0 3787 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_7 3882 60) (Block.part data3_8 0 3741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 3882 60 (by decide +kernel)) (Block.ok.part holds3_8 0 3741 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.part data3_7 145 3737)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_7 145 3737 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 515 3427) (Block.part data3_7 0 145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 515 3427 (by decide +kernel)) (Block.ok.part holds3_7 0 145 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 1034 2909) (Block.part data3_6 0 515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1034 2909 (by decide +kernel)) (Block.ok.part holds3_6 0 515 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 1492 2450) (Block.part data3_5 0 1034))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1492 2450 (by decide +kernel)) (Block.ok.part holds3_5 0 1034 (by decide +kernel)))
