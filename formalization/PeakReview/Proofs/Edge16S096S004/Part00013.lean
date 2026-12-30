module

public import PeakReview.Proofs.Edge16S096S004.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,325 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_8 2143 1730) (Block.part data4_9 0 1476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2143 1730 (by decide +kernel)) (Block.ok.part holds4_9 0 1476 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_7 2764 1109) (Block.part data4_8 0 2143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2764 1109 (by decide +kernel)) (Block.ok.part holds4_8 0 2143 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_6 3366 507) (Block.part data4_7 0 2764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 3366 507 (by decide +kernel)) (Block.ok.part holds4_7 0 2764 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_5 3872 1) (Block.part data4_6 0 3366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3872 1 (by decide +kernel)) (Block.ok.part holds4_6 0 3366 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.part data4_5 498 3374)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_5 498 3374 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 962 2912) (Block.part data4_5 0 498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 962 2912 (by decide +kernel)) (Block.ok.part holds4_5 0 498 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 1507 2366) (Block.part data4_4 0 962))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 1507 2366 (by decide +kernel)) (Block.ok.part holds4_4 0 962 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 2009 1864) (Block.part data4_3 0 1507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2009 1864 (by decide +kernel)) (Block.ok.part holds4_3 0 1507 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 2670 1203) (Block.part data4_2 0 2009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2670 1203 (by decide +kernel)) (Block.ok.part holds4_2 0 2009 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3328 545) (Block.part data4_1 0 2670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3328 545 (by decide +kernel)) (Block.ok.part holds4_1 0 2670 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3328)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3328 (by decide +kernel))

theorem holds2_16 : Block.ok 16 data2_16 :=
  Block.pass (b := (Block.add (Block.part data3_16 3873 93) data3_17)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_16 3873 93 (by decide +kernel)) holds3_17)

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.add (Block.part data3_15 3707 259) (Block.part data3_16 0 3873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_15 3707 259 (by decide +kernel)) (Block.ok.part holds3_16 0 3873 (by decide +kernel)))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_14 3631 335) (Block.part data3_15 0 3707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 3631 335 (by decide +kernel)) (Block.ok.part holds3_15 0 3707 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_13 3463 503) (Block.part data3_14 0 3631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 3463 503 (by decide +kernel)) (Block.ok.part holds3_14 0 3631 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_12 3307 659) (Block.part data3_13 0 3463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 3307 659 (by decide +kernel)) (Block.ok.part holds3_13 0 3463 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_11 3263 703) (Block.part data3_12 0 3307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 3263 703 (by decide +kernel)) (Block.ok.part holds3_12 0 3307 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_10 2896 1070) (Block.part data3_11 0 3263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 2896 1070 (by decide +kernel)) (Block.ok.part holds3_11 0 3263 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_9 2578 1388) (Block.part data3_10 0 2896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 2578 1388 (by decide +kernel)) (Block.ok.part holds3_10 0 2896 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 2364 1602) (Block.part data3_9 0 2578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 2364 1602 (by decide +kernel)) (Block.ok.part holds3_9 0 2578 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 2058 1908) (Block.part data3_8 0 2364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 2058 1908 (by decide +kernel)) (Block.ok.part holds3_8 0 2364 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 1561 2405) (Block.part data3_7 0 2058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 1561 2405 (by decide +kernel)) (Block.ok.part holds3_7 0 2058 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 1260 2706) (Block.part data3_6 0 1561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1260 2706 (by decide +kernel)) (Block.ok.part holds3_6 0 1561 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 846 3120) (Block.part data3_5 0 1260))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 846 3120 (by decide +kernel)) (Block.ok.part holds3_5 0 1260 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 567 3399) (Block.part data3_4 0 846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 567 3399 (by decide +kernel)) (Block.ok.part holds3_4 0 846 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 230 3736) (Block.part data3_3 0 567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 230 3736 (by decide +kernel)) (Block.ok.part holds3_3 0 567 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 139 3827) (Block.part data3_2 0 230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 139 3827 (by decide +kernel)) (Block.ok.part holds3_2 0 230 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 139 (by decide +kernel)))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_15 3038 906) data2_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_15 3038 906 (by decide +kernel)) holds2_16)

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_14 2020 1924) (Block.part data2_15 0 3038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_14 2020 1924 (by decide +kernel)) (Block.ok.part holds2_15 0 3038 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_13 1155 2790) (Block.part data2_14 0 2020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 1155 2790 (by decide +kernel)) (Block.ok.part holds2_14 0 2020 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_12 377 3567) (Block.part data2_13 0 1155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 377 3567 (by decide +kernel)) (Block.ok.part holds2_13 0 1155 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_10 3599 346) (Block.add data2_11 (Block.part data2_12 0 377)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 3599 346 (by decide +kernel)) (Block.ok.add holds2_11 (Block.ok.part holds2_12 0 377 (by decide +kernel))))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_9 2649 1295) (Block.part data2_10 0 3599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 2649 1295 (by decide +kernel)) (Block.ok.part holds2_10 0 3599 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_8 1808 2136) (Block.part data2_9 0 2649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 1808 2136 (by decide +kernel)) (Block.ok.part holds2_9 0 2649 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_7 989 2955) (Block.part data2_8 0 1808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 989 2955 (by decide +kernel)) (Block.ok.part holds2_8 0 1808 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_6 261 3684) (Block.part data2_7 0 989))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 261 3684 (by decide +kernel)) (Block.ok.part holds2_7 0 989 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 3512 432) (Block.add data2_5 (Block.part data2_6 0 261)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 3512 432 (by decide +kernel)) (Block.ok.add holds2_5 (Block.ok.part holds2_6 0 261 (by decide +kernel))))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 2585 1360) (Block.part data2_4 0 3512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2585 1360 (by decide +kernel)) (Block.ok.part holds2_4 0 3512 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 1699 2245) (Block.part data2_3 0 2585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1699 2245 (by decide +kernel)) (Block.ok.part holds2_3 0 2585 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 836 3108) (Block.part data2_2 0 1699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 836 3108 (by decide +kernel)) (Block.ok.part holds2_2 0 1699 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 836 (by decide +kernel)))
