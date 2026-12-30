module

public import PeakReview.Proofs.Edge16S051S002.Part00006

/-! Terminal root 16. The kernel checks every transition on 79,018 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 2808 1117) (Block.part data2_9 0 3293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 2808 1117 (by decide +kernel)) (Block.ok.part holds2_9 0 3293 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 2381 1545) (Block.part data2_8 0 2808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 2381 1545 (by decide +kernel)) (Block.ok.part holds2_8 0 2808 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 1917 2008) (Block.part data2_7 0 2381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1917 2008 (by decide +kernel)) (Block.ok.part holds2_7 0 2381 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 1621 2304) (Block.part data2_6 0 1917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1621 2304 (by decide +kernel)) (Block.ok.part holds2_6 0 1917 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 1345 2580) (Block.part data2_5 0 1621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1345 2580 (by decide +kernel)) (Block.ok.part holds2_5 0 1621 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 911 3014) (Block.part data2_4 0 1345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 911 3014 (by decide +kernel)) (Block.ok.part holds2_4 0 1345 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 716 3209) (Block.part data2_3 0 911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 716 3209 (by decide +kernel)) (Block.ok.part holds2_3 0 911 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 512 3413) (Block.part data2_2 0 716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 512 3413 (by decide +kernel)) (Block.ok.part holds2_2 0 716 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 512 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_12 2828 1078) data1_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 2828 1078 (by decide +kernel)) holds1_13)

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_11 1780 2125) (Block.part data1_12 0 2828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 1780 2125 (by decide +kernel)) (Block.ok.part holds1_12 0 2828 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_10 997 2909) (Block.part data1_11 0 1780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 997 2909 (by decide +kernel)) (Block.ok.part holds1_11 0 1780 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_9 164 3741) (Block.part data1_10 0 997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 164 3741 (by decide +kernel)) (Block.ok.part holds1_10 0 997 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_7 3041 864) (Block.add data1_8 (Block.part data1_9 0 164)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 3041 864 (by decide +kernel)) (Block.ok.add holds1_8 (Block.ok.part holds1_9 0 164 (by decide +kernel))))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_6 1817 2089) (Block.part data1_7 0 3041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1817 2089 (by decide +kernel)) (Block.ok.part holds1_7 0 3041 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_5 654 3252) (Block.part data1_6 0 1817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 654 3252 (by decide +kernel)) (Block.ok.part holds1_6 0 1817 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 3383 523) (Block.add data1_4 (Block.part data1_5 0 654)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3383 523 (by decide +kernel)) (Block.ok.add holds1_4 (Block.ok.part holds1_5 0 654 (by decide +kernel))))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 2210 1695) (Block.part data1_3 0 3383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 2210 1695 (by decide +kernel)) (Block.ok.part holds1_3 0 3383 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 1186 2720) (Block.part data1_2 0 2210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 1186 2720 (by decide +kernel)) (Block.ok.part holds1_2 0 2210 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 1186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 1186 (by decide +kernel)))
