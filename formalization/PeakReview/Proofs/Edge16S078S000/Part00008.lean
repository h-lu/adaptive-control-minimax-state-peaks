module

public import PeakReview.Proofs.Edge16S078S000.Part00006

/-! Terminal root 16. The kernel checks every transition on 37,775 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_7 1811 1909) (Block.part data1_8 0 1486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1811 1909 (by decide +kernel)) (Block.ok.part holds1_8 0 1486 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_6 2074 1646) (Block.part data1_7 0 1811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2074 1646 (by decide +kernel)) (Block.ok.part holds1_7 0 1811 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_5 2418 1302) (Block.part data1_6 0 2074))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 2418 1302 (by decide +kernel)) (Block.ok.part holds1_6 0 2074 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_4 2829 891) (Block.part data1_5 0 2418))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2829 891 (by decide +kernel)) (Block.ok.part holds1_5 0 2418 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_3 3380 340) (Block.part data1_4 0 2829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3380 340 (by decide +kernel)) (Block.ok.part holds1_4 0 2829 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.part data1_3 292 3088)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 292 3088 (by decide +kernel))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 1047 2673) (Block.part data1_3 0 292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1047 2673 (by decide +kernel)) (Block.ok.part holds1_3 0 292 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 1771 1949) (Block.part data1_2 0 1047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 1771 1949 (by decide +kernel)) (Block.ok.part holds1_2 0 1047 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2688 1031) (Block.part data1_1 0 1771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2688 1031 (by decide +kernel)) (Block.ok.part holds1_1 0 1771 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2688)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2688 (by decide +kernel))
