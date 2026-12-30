module

public import PeakReview.Proofs.Edge20S014S001.Part00013

/-! Terminal root 20. The kernel checks every transition on 59,256 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds1_2 : Block.ok 20 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 3315 551) (Block.part data2_2 0 3271))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3315 551 (by decide +kernel)) (Block.ok.part holds2_2 0 3271 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3580 285) (Block.part data2_1 0 3315))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3580 285 (by decide +kernel)) (Block.ok.part holds2_1 0 3315 (by decide +kernel)))

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3580)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3580 (by decide +kernel))

theorem holds0_11 : Block.ok 20 data0_11 :=
  Block.pass (b := (Block.part data1_10 561 3192)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_10 561 3192 (by decide +kernel))

theorem holds0_10 : Block.ok 20 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 936 2817) (Block.part data1_10 0 561))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 936 2817 (by decide +kernel)) (Block.ok.part holds1_10 0 561 (by decide +kernel)))

theorem holds0_9 : Block.ok 20 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 1301 2451) (Block.part data1_9 0 936))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 1301 2451 (by decide +kernel)) (Block.ok.part holds1_9 0 936 (by decide +kernel)))

theorem holds0_8 : Block.ok 20 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 1608 2145) (Block.part data1_8 0 1301))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1608 2145 (by decide +kernel)) (Block.ok.part holds1_8 0 1301 (by decide +kernel)))

theorem holds0_7 : Block.ok 20 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 1670 2083) (Block.part data1_7 0 1608))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1670 2083 (by decide +kernel)) (Block.ok.part holds1_7 0 1608 (by decide +kernel)))

theorem holds0_6 : Block.ok 20 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 1867 1885) (Block.part data1_6 0 1670))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1867 1885 (by decide +kernel)) (Block.ok.part holds1_6 0 1670 (by decide +kernel)))

theorem holds0_5 : Block.ok 20 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 2127 1626) (Block.part data1_5 0 1867))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2127 1626 (by decide +kernel)) (Block.ok.part holds1_5 0 1867 (by decide +kernel)))

theorem holds0_4 : Block.ok 20 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 2376 1377) (Block.part data1_4 0 2127))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2376 1377 (by decide +kernel)) (Block.ok.part holds1_4 0 2127 (by decide +kernel)))

theorem holds0_3 : Block.ok 20 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 2625 1127) (Block.part data1_3 0 2376))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 2625 1127 (by decide +kernel)) (Block.ok.part holds1_3 0 2376 (by decide +kernel)))

theorem holds0_2 : Block.ok 20 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 2978 775) (Block.part data1_2 0 2625))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2978 775 (by decide +kernel)) (Block.ok.part holds1_2 0 2625 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3310 442) (Block.part data1_1 0 2978))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3310 442 (by decide +kernel)) (Block.ok.part holds1_1 0 2978 (by decide +kernel)))

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3310)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3310 (by decide +kernel))
