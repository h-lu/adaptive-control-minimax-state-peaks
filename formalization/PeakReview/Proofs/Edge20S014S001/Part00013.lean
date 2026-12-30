module

public import PeakReview.Proofs.Edge20S014S001.Part00006

/-! Terminal root 20. The kernel checks every transition on 162,016 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds4_11 : Block.ok 20 data4_11 :=
  Block.pass (b := (Block.part data5_10 622 3292)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_10 622 3292 (by decide +kernel))

theorem holds4_10 : Block.ok 20 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_9 990 2924) (Block.part data5_10 0 622))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 990 2924 (by decide +kernel)) (Block.ok.part holds5_10 0 622 (by decide +kernel)))

theorem holds4_9 : Block.ok 20 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_8 1143 2771) (Block.part data5_9 0 990))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 1143 2771 (by decide +kernel)) (Block.ok.part holds5_9 0 990 (by decide +kernel)))

theorem holds4_8 : Block.ok 20 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_7 1125 2789) (Block.part data5_8 0 1143))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 1125 2789 (by decide +kernel)) (Block.ok.part holds5_8 0 1143 (by decide +kernel)))

theorem holds4_7 : Block.ok 20 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_6 1164 2750) (Block.part data5_7 0 1125))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1164 2750 (by decide +kernel)) (Block.ok.part holds5_7 0 1125 (by decide +kernel)))

theorem holds4_6 : Block.ok 20 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_5 1093 2821) (Block.part data5_6 0 1164))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 1093 2821 (by decide +kernel)) (Block.ok.part holds5_6 0 1164 (by decide +kernel)))

theorem holds4_5 : Block.ok 20 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_4 1080 2834) (Block.part data5_5 0 1093))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 1080 2834 (by decide +kernel)) (Block.ok.part holds5_5 0 1093 (by decide +kernel)))

theorem holds4_4 : Block.ok 20 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_3 1366 2548) (Block.part data5_4 0 1080))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1366 2548 (by decide +kernel)) (Block.ok.part holds5_4 0 1080 (by decide +kernel)))

theorem holds4_3 : Block.ok 20 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 1884 2030) (Block.part data5_3 0 1366))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1884 2030 (by decide +kernel)) (Block.ok.part holds5_3 0 1366 (by decide +kernel)))

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 2859 1055) (Block.part data5_2 0 1884))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2859 1055 (by decide +kernel)) (Block.ok.part holds5_2 0 1884 (by decide +kernel)))

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 3452 462) (Block.part data5_1 0 2859))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3452 462 (by decide +kernel)) (Block.ok.part holds5_1 0 2859 (by decide +kernel)))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 3452)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 3452 (by decide +kernel))

theorem holds3_10 : Block.ok 20 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_10 3454 342) data4_11)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 3454 342 (by decide +kernel)) holds4_11)

theorem holds3_9 : Block.ok 20 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_9 3015 781) (Block.part data4_10 0 3454))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 3015 781 (by decide +kernel)) (Block.ok.part holds4_10 0 3454 (by decide +kernel)))

theorem holds3_8 : Block.ok 20 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_8 2537 1259) (Block.part data4_9 0 3015))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2537 1259 (by decide +kernel)) (Block.ok.part holds4_9 0 3015 (by decide +kernel)))

theorem holds3_7 : Block.ok 20 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_7 2009 1787) (Block.part data4_8 0 2537))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2009 1787 (by decide +kernel)) (Block.ok.part holds4_8 0 2537 (by decide +kernel)))

theorem holds3_6 : Block.ok 20 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_6 1228 2568) (Block.part data4_7 0 2009))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1228 2568 (by decide +kernel)) (Block.ok.part holds4_7 0 2009 (by decide +kernel)))

theorem holds3_5 : Block.ok 20 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_5 435 3361) (Block.part data4_6 0 1228))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 435 3361 (by decide +kernel)) (Block.ok.part holds4_6 0 1228 (by decide +kernel)))

theorem holds3_4 : Block.ok 20 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 2 3794) (Block.part data4_5 0 435))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2 3794 (by decide +kernel)) (Block.ok.part holds4_5 0 435 (by decide +kernel)))

theorem holds3_3 : Block.ok 20 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 3601 195) (Block.add data4_3 (Block.part data4_4 0 2)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3601 195 (by decide +kernel)) (Block.ok.add holds4_3 (Block.ok.part holds4_4 0 2 (by decide +kernel))))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 3676 120) (Block.part data4_2 0 3601))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3676 120 (by decide +kernel)) (Block.ok.part holds4_2 0 3601 (by decide +kernel)))

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3728 68) (Block.part data4_1 0 3676))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3728 68 (by decide +kernel)) (Block.ok.part holds4_1 0 3676 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3728)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3728 (by decide +kernel))

theorem holds2_10 : Block.ok 20 data2_10 :=
  Block.pass (b := (Block.part data3_10 295 3698)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_10 295 3698 (by decide +kernel))

theorem holds2_9 : Block.ok 20 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_9 506 3487) (Block.part data3_10 0 295))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 506 3487 (by decide +kernel)) (Block.ok.part holds3_10 0 295 (by decide +kernel)))

theorem holds2_8 : Block.ok 20 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 576 3416) (Block.part data3_9 0 506))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 576 3416 (by decide +kernel)) (Block.ok.part holds3_9 0 506 (by decide +kernel)))

theorem holds2_7 : Block.ok 20 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 632 3361) (Block.part data3_8 0 576))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 632 3361 (by decide +kernel)) (Block.ok.part holds3_8 0 576 (by decide +kernel)))

theorem holds2_6 : Block.ok 20 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 389 3603) (Block.part data3_7 0 632))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 389 3603 (by decide +kernel)) (Block.ok.part holds3_7 0 632 (by decide +kernel)))

theorem holds2_5 : Block.ok 20 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 3988 4) (Block.add data3_5 (Block.part data3_6 0 389)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3988 4 (by decide +kernel)) (Block.ok.add holds3_5 (Block.ok.part holds3_6 0 389 (by decide +kernel))))

theorem holds2_4 : Block.ok 20 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 3826 167) (Block.part data3_4 0 3988))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3826 167 (by decide +kernel)) (Block.ok.part holds3_4 0 3988 (by decide +kernel)))

theorem holds2_3 : Block.ok 20 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 3855 137) (Block.part data3_3 0 3826))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 3855 137 (by decide +kernel)) (Block.ok.part holds3_3 0 3826 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 3954 39) (Block.part data3_2 0 3855))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3954 39 (by decide +kernel)) (Block.ok.part holds3_2 0 3855 (by decide +kernel)))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.part data3_1 9 3945)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 9 3945 (by decide +kernel))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 9))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 9 (by decide +kernel)))

theorem holds1_10 : Block.ok 20 data1_10 :=
  Block.pass (b := (Block.part data2_10 195 3671)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_10 195 3671 (by decide +kernel))

theorem holds1_9 : Block.ok 20 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_9 242 3624) (Block.part data2_10 0 195))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 242 3624 (by decide +kernel)) (Block.ok.part holds2_10 0 195 (by decide +kernel)))

theorem holds1_8 : Block.ok 20 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 206 3660) (Block.part data2_9 0 242))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 206 3660 (by decide +kernel)) (Block.ok.part holds2_9 0 242 (by decide +kernel)))

theorem holds1_7 : Block.ok 20 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 2 3864) (Block.part data2_8 0 206))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 2 3864 (by decide +kernel)) (Block.ok.part holds2_8 0 206 (by decide +kernel)))

theorem holds1_6 : Block.ok 20 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 3652 213) (Block.add data2_6 (Block.part data2_7 0 2)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 3652 213 (by decide +kernel)) (Block.ok.add holds2_6 (Block.ok.part holds2_7 0 2 (by decide +kernel))))

theorem holds1_5 : Block.ok 20 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 3487 379) (Block.part data2_5 0 3652))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 3487 379 (by decide +kernel)) (Block.ok.part holds2_5 0 3652 (by decide +kernel)))

theorem holds1_4 : Block.ok 20 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 3357 509) (Block.part data2_4 0 3487))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3357 509 (by decide +kernel)) (Block.ok.part holds2_4 0 3487 (by decide +kernel)))

theorem holds1_3 : Block.ok 20 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 3271 595) (Block.part data2_3 0 3357))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 3271 595 (by decide +kernel)) (Block.ok.part holds2_3 0 3357 (by decide +kernel)))
