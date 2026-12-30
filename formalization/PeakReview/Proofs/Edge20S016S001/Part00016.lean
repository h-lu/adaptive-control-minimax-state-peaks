module

public import PeakReview.Proofs.Edge20S016S001.Part00013

/-! Terminal root 20. The kernel checks every transition on 55,015 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds1_2 : Block.ok 20 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 3795 191) (Block.part data2_2 0 3702))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3795 191 (by decide +kernel)) (Block.ok.part holds2_2 0 3702 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3828 157) (Block.part data2_1 0 3795))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3828 157 (by decide +kernel)) (Block.ok.part holds2_1 0 3795 (by decide +kernel)))

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3828)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3828 (by decide +kernel))

theorem holds0_10 : Block.ok 20 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 3818 151) data1_10)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 3818 151 (by decide +kernel)) holds1_10)

theorem holds0_9 : Block.ok 20 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 3823 146) (Block.part data1_9 0 3818))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 3823 146 (by decide +kernel)) (Block.ok.part holds1_9 0 3818 (by decide +kernel)))

theorem holds0_8 : Block.ok 20 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 3907 63) (Block.part data1_8 0 3823))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 3907 63 (by decide +kernel)) (Block.ok.part holds1_8 0 3823 (by decide +kernel)))

theorem holds0_7 : Block.ok 20 data0_7 :=
  Block.pass (b := (Block.part data1_7 72 3835)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_7 72 3835 (by decide +kernel))

theorem holds0_6 : Block.ok 20 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 129 3840) (Block.part data1_7 0 72))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 129 3840 (by decide +kernel)) (Block.ok.part holds1_7 0 72 (by decide +kernel)))

theorem holds0_5 : Block.ok 20 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 108 3861) (Block.part data1_6 0 129))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 108 3861 (by decide +kernel)) (Block.ok.part holds1_6 0 129 (by decide +kernel)))

theorem holds0_4 : Block.ok 20 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 3961 9) (Block.add data1_4 (Block.part data1_5 0 108)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3961 9 (by decide +kernel)) (Block.ok.add holds1_4 (Block.ok.part holds1_5 0 108 (by decide +kernel))))

theorem holds0_3 : Block.ok 20 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 3845 124) (Block.part data1_3 0 3961))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3845 124 (by decide +kernel)) (Block.ok.part holds1_3 0 3961 (by decide +kernel)))

theorem holds0_2 : Block.ok 20 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3816 153) (Block.part data1_2 0 3845))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3816 153 (by decide +kernel)) (Block.ok.part holds1_2 0 3845 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3856 113) (Block.part data1_1 0 3816))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3856 113 (by decide +kernel)) (Block.ok.part holds1_1 0 3816 (by decide +kernel)))

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3856)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3856 (by decide +kernel))
