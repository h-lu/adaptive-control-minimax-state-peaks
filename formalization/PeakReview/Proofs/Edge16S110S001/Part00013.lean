module

public import PeakReview.Proofs.Edge16S110S001.Part00006

/-! Terminal root 16. The kernel checks every transition on 159,733 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_10 3830 35) data4_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 3830 35 (by decide +kernel)) holds4_11)

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_9 3804 62) (Block.part data4_10 0 3830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 3804 62 (by decide +kernel)) (Block.ok.part holds4_10 0 3830 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_8 3821 44) (Block.part data4_9 0 3804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 3821 44 (by decide +kernel)) (Block.ok.part holds4_9 0 3804 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_7 3705 161) (Block.part data4_8 0 3821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 3705 161 (by decide +kernel)) (Block.ok.part holds4_8 0 3821 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_6 3681 184) (Block.part data4_7 0 3705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 3681 184 (by decide +kernel)) (Block.ok.part holds4_7 0 3705 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 3644 222) (Block.part data4_6 0 3681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3644 222 (by decide +kernel)) (Block.ok.part holds4_6 0 3681 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 3666 199) (Block.part data4_5 0 3644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3666 199 (by decide +kernel)) (Block.ok.part holds4_5 0 3644 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 3659 207) (Block.part data4_4 0 3666))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3659 207 (by decide +kernel)) (Block.ok.part holds4_4 0 3666 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 3768 97) (Block.part data4_3 0 3659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3768 97 (by decide +kernel)) (Block.ok.part holds4_3 0 3659 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_2 24 3744)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 24 3744 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 36 3830) (Block.part data4_2 0 24))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 36 3830 (by decide +kernel)) (Block.ok.part holds4_2 0 24 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 36))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 36 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_10 3758 39) data3_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 3758 39 (by decide +kernel)) holds3_11)

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_9 3748 49) (Block.part data3_10 0 3758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 3748 49 (by decide +kernel)) (Block.ok.part holds3_10 0 3758 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.part data3_9 8 3740)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_9 8 3740 (by decide +kernel))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 84 3713) (Block.part data3_9 0 8))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 84 3713 (by decide +kernel)) (Block.ok.part holds3_9 0 8 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 89 3708) (Block.part data3_8 0 84))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 89 3708 (by decide +kernel)) (Block.ok.part holds3_8 0 84 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 3718 79) (Block.add data3_6 (Block.part data3_7 0 89)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3718 79 (by decide +kernel)) (Block.ok.add holds3_6 (Block.ok.part holds3_7 0 89 (by decide +kernel))))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 3674 123) (Block.part data3_5 0 3718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3674 123 (by decide +kernel)) (Block.ok.part holds3_5 0 3718 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 3667 130) (Block.part data3_4 0 3674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3667 130 (by decide +kernel)) (Block.ok.part holds3_4 0 3674 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 3782 15) (Block.part data3_3 0 3667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 3782 15 (by decide +kernel)) (Block.ok.part holds3_3 0 3667 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_2 98 3684)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 98 3684 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 164 3633) (Block.part data3_2 0 98))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 164 3633 (by decide +kernel)) (Block.ok.part holds3_2 0 98 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 164 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.part data2_11 263 3557)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_11 263 3557 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_10 458 3361) (Block.part data2_11 0 263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 458 3361 (by decide +kernel)) (Block.ok.part holds2_11 0 263 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 668 3152) (Block.part data2_10 0 458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 668 3152 (by decide +kernel)) (Block.ok.part holds2_10 0 458 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 957 2862) (Block.part data2_9 0 668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 957 2862 (by decide +kernel)) (Block.ok.part holds2_9 0 668 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 1195 2625) (Block.part data2_8 0 957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1195 2625 (by decide +kernel)) (Block.ok.part holds2_8 0 957 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 1535 2284) (Block.part data2_7 0 1195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1535 2284 (by decide +kernel)) (Block.ok.part holds2_7 0 1195 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 1940 1880) (Block.part data2_6 0 1535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1940 1880 (by decide +kernel)) (Block.ok.part holds2_6 0 1535 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 2336 1483) (Block.part data2_5 0 1940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2336 1483 (by decide +kernel)) (Block.ok.part holds2_5 0 1940 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 2648 1172) (Block.part data2_4 0 2336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2648 1172 (by decide +kernel)) (Block.ok.part holds2_4 0 2336 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 2982 837) (Block.part data2_3 0 2648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2982 837 (by decide +kernel)) (Block.ok.part holds2_3 0 2648 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 3346 474) (Block.part data2_2 0 2982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3346 474 (by decide +kernel)) (Block.ok.part holds2_2 0 2982 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3725 94) (Block.part data2_1 0 3346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3725 94 (by decide +kernel)) (Block.ok.part holds2_1 0 3346 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3725)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3725 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_12 57 3685)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_12 57 3685 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_10 3690 52) (Block.add data1_11 (Block.part data1_12 0 57)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 3690 52 (by decide +kernel)) (Block.ok.add holds1_11 (Block.ok.part holds1_12 0 57 (by decide +kernel))))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 3636 106) (Block.part data1_10 0 3690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 3636 106 (by decide +kernel)) (Block.ok.part holds1_10 0 3690 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 3544 198) (Block.part data1_9 0 3636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 3544 198 (by decide +kernel)) (Block.ok.part holds1_9 0 3636 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 3490 252) (Block.part data1_8 0 3544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 3490 252 (by decide +kernel)) (Block.ok.part holds1_8 0 3544 (by decide +kernel)))
