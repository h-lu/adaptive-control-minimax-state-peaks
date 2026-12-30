module

public import PeakReview.Proofs.Edge20S014S004.Part00013

/-! Terminal root 20. The kernel checks every transition on 105,672 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds2_3 : Block.ok 20 data2_3 :=
  Block.pass (b := (Block.part data3_3 116 3858)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 116 3858 (by decide +kernel))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 4022 8) (Block.add data3_2 (Block.part data3_3 0 116)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 4022 8 (by decide +kernel)) (Block.ok.add holds3_2 (Block.ok.part holds3_3 0 116 (by decide +kernel))))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3952 78) (Block.part data3_1 0 4022))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3952 78 (by decide +kernel)) (Block.ok.part holds3_1 0 4022 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3952)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3952 (by decide +kernel))

theorem holds1_10 : Block.ok 20 data1_10 :=
  Block.pass (b := (Block.part data2_10 330 3394)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_10 330 3394 (by decide +kernel))

theorem holds1_9 : Block.ok 20 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_9 785 2939) (Block.part data2_10 0 330))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 785 2939 (by decide +kernel)) (Block.ok.part holds2_10 0 330 (by decide +kernel)))

theorem holds1_8 : Block.ok 20 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 1180 2543) (Block.part data2_9 0 785))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 1180 2543 (by decide +kernel)) (Block.ok.part holds2_9 0 785 (by decide +kernel)))

theorem holds1_7 : Block.ok 20 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 1453 2271) (Block.part data2_8 0 1180))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1453 2271 (by decide +kernel)) (Block.ok.part holds2_8 0 1180 (by decide +kernel)))

theorem holds1_6 : Block.ok 20 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 1644 2080) (Block.part data2_7 0 1453))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1644 2080 (by decide +kernel)) (Block.ok.part holds2_7 0 1453 (by decide +kernel)))

theorem holds1_5 : Block.ok 20 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 1756 1967) (Block.part data2_6 0 1644))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1756 1967 (by decide +kernel)) (Block.ok.part holds2_6 0 1644 (by decide +kernel)))

theorem holds1_4 : Block.ok 20 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 1645 2079) (Block.part data2_5 0 1756))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1645 2079 (by decide +kernel)) (Block.ok.part holds2_5 0 1756 (by decide +kernel)))

theorem holds1_3 : Block.ok 20 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 1309 2415) (Block.part data2_4 0 1645))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1309 2415 (by decide +kernel)) (Block.ok.part holds2_4 0 1645 (by decide +kernel)))

theorem holds1_2 : Block.ok 20 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 672 3051) (Block.part data2_3 0 1309))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 672 3051 (by decide +kernel)) (Block.ok.part holds2_3 0 1309 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 202 3522) (Block.part data2_2 0 672))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 202 3522 (by decide +kernel)) (Block.ok.part holds2_2 0 672 (by decide +kernel)))

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 202))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 202 (by decide +kernel)))

theorem holds0_11 : Block.ok 20 data0_11 :=
  Block.pass (b := (Block.part data1_10 530 3360)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_10 530 3360 (by decide +kernel))

theorem holds0_10 : Block.ok 20 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 1239 2650) (Block.part data1_10 0 530))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 1239 2650 (by decide +kernel)) (Block.ok.part holds1_10 0 530 (by decide +kernel)))

theorem holds0_9 : Block.ok 20 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 1988 1901) (Block.part data1_9 0 1239))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 1988 1901 (by decide +kernel)) (Block.ok.part holds1_9 0 1239 (by decide +kernel)))

theorem holds0_8 : Block.ok 20 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 2621 1268) (Block.part data1_8 0 1988))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 2621 1268 (by decide +kernel)) (Block.ok.part holds1_8 0 1988 (by decide +kernel)))

theorem holds0_7 : Block.ok 20 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 3065 824) (Block.part data1_7 0 2621))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 3065 824 (by decide +kernel)) (Block.ok.part holds1_7 0 2621 (by decide +kernel)))

theorem holds0_6 : Block.ok 20 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 3406 483) (Block.part data1_6 0 3065))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3406 483 (by decide +kernel)) (Block.ok.part holds1_6 0 3065 (by decide +kernel)))

theorem holds0_5 : Block.ok 20 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 3703 186) (Block.part data1_5 0 3406))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3703 186 (by decide +kernel)) (Block.ok.part holds1_5 0 3406 (by decide +kernel)))

theorem holds0_4 : Block.ok 20 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 3839 50) (Block.part data1_4 0 3703))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3839 50 (by decide +kernel)) (Block.ok.part holds1_4 0 3703 (by decide +kernel)))

theorem holds0_3 : Block.ok 20 data0_3 :=
  Block.pass (b := (Block.part data1_3 26 3813)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 26 3813 (by decide +kernel))

theorem holds0_2 : Block.ok 20 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3870 19) (Block.add data1_2 (Block.part data1_3 0 26)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3870 19 (by decide +kernel)) (Block.ok.add holds1_2 (Block.ok.part holds1_3 0 26 (by decide +kernel))))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3797 92) (Block.part data1_1 0 3870))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3797 92 (by decide +kernel)) (Block.ok.part holds1_1 0 3870 (by decide +kernel)))

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3797)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3797 (by decide +kernel))
