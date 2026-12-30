module

public import PeakReview.Proofs.Edge20S014S002.Part00006

/-! Terminal root 20. The kernel checks every transition on 75,825 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds1_6 : Block.ok 20 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 1349 2613) (Block.part data2_6 0 1184))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1349 2613 (by decide +kernel)) (Block.ok.part holds2_6 0 1184 (by decide +kernel)))

theorem holds1_5 : Block.ok 20 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 1673 2290) (Block.part data2_5 0 1349))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1673 2290 (by decide +kernel)) (Block.ok.part holds2_5 0 1349 (by decide +kernel)))

theorem holds1_4 : Block.ok 20 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 2226 1736) (Block.part data2_4 0 1673))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2226 1736 (by decide +kernel)) (Block.ok.part holds2_4 0 1673 (by decide +kernel)))

theorem holds1_3 : Block.ok 20 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 2680 1282) (Block.part data2_3 0 2226))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2680 1282 (by decide +kernel)) (Block.ok.part holds2_3 0 2226 (by decide +kernel)))

theorem holds1_2 : Block.ok 20 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 3060 902) (Block.part data2_2 0 2680))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3060 902 (by decide +kernel)) (Block.ok.part holds2_2 0 2680 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3587 375) (Block.part data2_1 0 3060))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3587 375 (by decide +kernel)) (Block.ok.part holds2_1 0 3060 (by decide +kernel)))

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3587)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3587 (by decide +kernel))

theorem holds0_11 : Block.ok 20 data0_11 :=
  Block.pass (b := (Block.part data1_9 440 3536)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_9 440 3536 (by decide +kernel))

theorem holds0_10 : Block.ok 20 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_8 992 2983) (Block.part data1_9 0 440))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 992 2983 (by decide +kernel)) (Block.ok.part holds1_9 0 440 (by decide +kernel)))

theorem holds0_9 : Block.ok 20 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_7 1707 2269) (Block.part data1_8 0 992))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1707 2269 (by decide +kernel)) (Block.ok.part holds1_8 0 992 (by decide +kernel)))

theorem holds0_8 : Block.ok 20 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_6 2429 1546) (Block.part data1_7 0 1707))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2429 1546 (by decide +kernel)) (Block.ok.part holds1_7 0 1707 (by decide +kernel)))

theorem holds0_7 : Block.ok 20 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_5 3015 960) (Block.part data1_6 0 2429))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3015 960 (by decide +kernel)) (Block.ok.part holds1_6 0 2429 (by decide +kernel)))

theorem holds0_6 : Block.ok 20 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_4 3530 446) (Block.part data1_5 0 3015))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3530 446 (by decide +kernel)) (Block.ok.part holds1_5 0 3015 (by decide +kernel)))

theorem holds0_5 : Block.ok 20 data0_5 :=
  Block.pass (b := (Block.part data1_4 295 3235)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_4 295 3235 (by decide +kernel))

theorem holds0_4 : Block.ok 20 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 961 3014) (Block.part data1_4 0 295))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 961 3014 (by decide +kernel)) (Block.ok.part holds1_4 0 295 (by decide +kernel)))

theorem holds0_3 : Block.ok 20 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 1636 2340) (Block.part data1_3 0 961))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1636 2340 (by decide +kernel)) (Block.ok.part holds1_3 0 961 (by decide +kernel)))

theorem holds0_2 : Block.ok 20 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 2379 1596) (Block.part data1_2 0 1636))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2379 1596 (by decide +kernel)) (Block.ok.part holds1_2 0 1636 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3200 775) (Block.part data1_1 0 2379))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3200 775 (by decide +kernel)) (Block.ok.part holds1_1 0 2379 (by decide +kernel)))

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3200)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3200 (by decide +kernel))
