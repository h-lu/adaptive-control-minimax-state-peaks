module

public import PeakReview.Proofs.Edge16S110S013.Part00034

/-! Terminal root 16. The kernel checks every transition on 167,864 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_13 3671 259) (Block.add data4_14 (Block.part data4_15 0 730)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 3671 259 (by decide +kernel)) (Block.ok.add holds4_14 (Block.ok.part holds4_15 0 730 (by decide +kernel))))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_12 2817 1113) (Block.part data4_13 0 3671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 2817 1113 (by decide +kernel)) (Block.ok.part holds4_13 0 3671 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_11 1832 2098) (Block.part data4_12 0 2817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 1832 2098 (by decide +kernel)) (Block.ok.part holds4_12 0 2817 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_10 665 3265) (Block.part data4_11 0 1832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 665 3265 (by decide +kernel)) (Block.ok.part holds4_11 0 1832 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 3507 423) (Block.add data4_9 (Block.part data4_10 0 665)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 3507 423 (by decide +kernel)) (Block.ok.add holds4_9 (Block.ok.part holds4_10 0 665 (by decide +kernel))))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_7 2458 1472) (Block.part data4_8 0 3507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2458 1472 (by decide +kernel)) (Block.ok.part holds4_8 0 3507 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_6 1407 2523) (Block.part data4_7 0 2458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1407 2523 (by decide +kernel)) (Block.ok.part holds4_7 0 2458 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_5 379 3551) (Block.part data4_6 0 1407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 379 3551 (by decide +kernel)) (Block.ok.part holds4_6 0 1407 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 3127 803) (Block.add data4_4 (Block.part data4_5 0 379)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3127 803 (by decide +kernel)) (Block.ok.add holds4_4 (Block.ok.part holds4_5 0 379 (by decide +kernel))))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 2138 1792) (Block.part data4_3 0 3127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2138 1792 (by decide +kernel)) (Block.ok.part holds4_3 0 3127 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 1014 2916) (Block.part data4_2 0 2138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1014 2916 (by decide +kernel)) (Block.ok.part holds4_2 0 2138 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 1014))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 1014 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_14 3380 604) data3_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 3380 604 (by decide +kernel)) holds3_15)

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_13 2712 1272) (Block.part data3_14 0 3380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 2712 1272 (by decide +kernel)) (Block.ok.part holds3_14 0 3380 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_12 2167 1817) (Block.part data3_13 0 2712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 2167 1817 (by decide +kernel)) (Block.ok.part holds3_13 0 2712 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_11 1624 2360) (Block.part data3_12 0 2167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 1624 2360 (by decide +kernel)) (Block.ok.part holds3_12 0 2167 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_10 1294 2690) (Block.part data3_11 0 1624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 1294 2690 (by decide +kernel)) (Block.ok.part holds3_11 0 1624 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_9 803 3181) (Block.part data3_10 0 1294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 803 3181 (by decide +kernel)) (Block.ok.part holds3_10 0 1294 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_8 211 3772) (Block.part data3_9 0 803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 211 3772 (by decide +kernel)) (Block.ok.part holds3_9 0 803 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 3632 352) (Block.add data3_7 (Block.part data3_8 0 211)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 3632 352 (by decide +kernel)) (Block.ok.add holds3_7 (Block.ok.part holds3_8 0 211 (by decide +kernel))))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 3022 962) (Block.part data3_6 0 3632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3022 962 (by decide +kernel)) (Block.ok.part holds3_6 0 3632 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 2296 1688) (Block.part data3_5 0 3022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2296 1688 (by decide +kernel)) (Block.ok.part holds3_5 0 3022 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 1544 2440) (Block.part data3_4 0 2296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1544 2440 (by decide +kernel)) (Block.ok.part holds3_4 0 2296 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 922 3062) (Block.part data3_3 0 1544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 922 3062 (by decide +kernel)) (Block.ok.part holds3_3 0 1544 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 466 3518) (Block.part data3_2 0 922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 466 3518 (by decide +kernel)) (Block.ok.part holds3_2 0 922 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 466 (by decide +kernel)))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.part data2_13 150 3843)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_13 150 3843 (by decide +kernel))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_12 154 3839) (Block.part data2_13 0 150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 154 3839 (by decide +kernel)) (Block.ok.part holds2_13 0 150 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_11 54 3938) (Block.part data2_12 0 154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 54 3938 (by decide +kernel)) (Block.ok.part holds2_12 0 154 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_10 38 3955) (Block.part data2_11 0 54))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 38 3955 (by decide +kernel)) (Block.ok.part holds2_11 0 54 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add data2_9 (Block.part data2_10 0 38))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_9 (Block.ok.part holds2_10 0 38 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.part data2_8 73 3919)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_8 73 3919 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 45 3948) (Block.part data2_8 0 73))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 45 3948 (by decide +kernel)) (Block.ok.part holds2_8 0 73 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 254 3739) (Block.part data2_7 0 45))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 254 3739 (by decide +kernel)) (Block.ok.part holds2_7 0 45 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 367 3625) (Block.part data2_6 0 254))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 367 3625 (by decide +kernel)) (Block.ok.part holds2_6 0 254 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 183 3810) (Block.part data2_5 0 367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 183 3810 (by decide +kernel)) (Block.ok.part holds2_5 0 367 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 3916 76) (Block.add data2_3 (Block.part data2_4 0 183)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 3916 76 (by decide +kernel)) (Block.ok.add holds2_3 (Block.ok.part holds2_4 0 183 (by decide +kernel))))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 3932 61) (Block.part data2_2 0 3916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3932 61 (by decide +kernel)) (Block.ok.part holds2_2 0 3916 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_1 24 3908)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 24 3908 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 24))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 24 (by decide +kernel)))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_12 3780 240) data1_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 3780 240 (by decide +kernel)) holds1_13)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_11 3579 442) (Block.part data1_12 0 3780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 3579 442 (by decide +kernel)) (Block.ok.part holds1_12 0 3780 (by decide +kernel)))
