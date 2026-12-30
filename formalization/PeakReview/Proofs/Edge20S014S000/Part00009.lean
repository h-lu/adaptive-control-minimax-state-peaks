module

public import PeakReview.Proofs.Edge20S014S000.Part00006

/-! Terminal root 20. The kernel checks every transition on 51,711 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 2850)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 2850 (by decide +kernel))

theorem holds0_11 : Block.ok 20 data0_11 :=
  Block.pass (b := (Block.part data1_9 258 3456)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_9 258 3456 (by decide +kernel))

theorem holds0_10 : Block.ok 20 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_8 677 3036) (Block.part data1_9 0 258))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 677 3036 (by decide +kernel)) (Block.ok.part holds1_9 0 258 (by decide +kernel)))

theorem holds0_9 : Block.ok 20 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_7 1173 2540) (Block.part data1_8 0 677))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1173 2540 (by decide +kernel)) (Block.ok.part holds1_8 0 677 (by decide +kernel)))

theorem holds0_8 : Block.ok 20 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_6 1717 1996) (Block.part data1_7 0 1173))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1717 1996 (by decide +kernel)) (Block.ok.part holds1_7 0 1173 (by decide +kernel)))

theorem holds0_7 : Block.ok 20 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_5 2267 1446) (Block.part data1_6 0 1717))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 2267 1446 (by decide +kernel)) (Block.ok.part holds1_6 0 1717 (by decide +kernel)))

theorem holds0_6 : Block.ok 20 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_4 2976 738) (Block.part data1_5 0 2267))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2976 738 (by decide +kernel)) (Block.ok.part holds1_5 0 2267 (by decide +kernel)))

theorem holds0_5 : Block.ok 20 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_3 3628 85) (Block.part data1_4 0 2976))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3628 85 (by decide +kernel)) (Block.ok.part holds1_4 0 2976 (by decide +kernel)))

theorem holds0_4 : Block.ok 20 data0_4 :=
  Block.pass (b := (Block.part data1_3 719 2909)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 719 2909 (by decide +kernel))

theorem holds0_3 : Block.ok 20 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 1426 2287) (Block.part data1_3 0 719))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1426 2287 (by decide +kernel)) (Block.ok.part holds1_3 0 719 (by decide +kernel)))

theorem holds0_2 : Block.ok 20 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 2089 1624) (Block.part data1_2 0 1426))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2089 1624 (by decide +kernel)) (Block.ok.part holds1_2 0 1426 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2847 866) (Block.part data1_1 0 2089))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2847 866 (by decide +kernel)) (Block.ok.part holds1_1 0 2089 (by decide +kernel)))

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2847)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2847 (by decide +kernel))
