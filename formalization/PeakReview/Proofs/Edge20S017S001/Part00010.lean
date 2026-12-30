module

public import PeakReview.Proofs.Edge20S017S001.Part00006

/-! Terminal root 20. The kernel checks every transition on 88,910 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds1_10 : Block.ok 20 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 885 3097) (Block.part data2_10 0 358))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 885 3097 (by decide +kernel)) (Block.ok.part holds2_10 0 358 (by decide +kernel)))

theorem holds1_9 : Block.ok 20 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 1342 2640) (Block.part data2_9 0 885))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 1342 2640 (by decide +kernel)) (Block.ok.part holds2_9 0 885 (by decide +kernel)))

theorem holds1_8 : Block.ok 20 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 1932 2050) (Block.part data2_8 0 1342))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1932 2050 (by decide +kernel)) (Block.ok.part holds2_8 0 1342 (by decide +kernel)))

theorem holds1_7 : Block.ok 20 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 2231 1751) (Block.part data2_7 0 1932))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 2231 1751 (by decide +kernel)) (Block.ok.part holds2_7 0 1932 (by decide +kernel)))

theorem holds1_6 : Block.ok 20 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 2150 1832) (Block.part data2_6 0 2231))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2150 1832 (by decide +kernel)) (Block.ok.part holds2_6 0 2231 (by decide +kernel)))

theorem holds1_5 : Block.ok 20 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 1971 2011) (Block.part data2_5 0 2150))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1971 2011 (by decide +kernel)) (Block.ok.part holds2_5 0 2150 (by decide +kernel)))

theorem holds1_4 : Block.ok 20 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 2097 1885) (Block.part data2_4 0 1971))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2097 1885 (by decide +kernel)) (Block.ok.part holds2_4 0 1971 (by decide +kernel)))

theorem holds1_3 : Block.ok 20 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 2382 1600) (Block.part data2_3 0 2097))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2382 1600 (by decide +kernel)) (Block.ok.part holds2_3 0 2097 (by decide +kernel)))

theorem holds1_2 : Block.ok 20 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2746 1236) (Block.part data2_2 0 2382))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2746 1236 (by decide +kernel)) (Block.ok.part holds2_2 0 2382 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3170 812) (Block.part data2_1 0 2746))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3170 812 (by decide +kernel)) (Block.ok.part holds2_1 0 2746 (by decide +kernel)))

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3170)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3170 (by decide +kernel))

theorem holds0_11 : Block.ok 20 data0_11 :=
  Block.pass (b := (Block.part data1_11 50 3739)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_11 50 3739 (by decide +kernel))

theorem holds0_10 : Block.ok 20 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_10 115 3673) (Block.part data1_11 0 50))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 115 3673 (by decide +kernel)) (Block.ok.part holds1_11 0 50 (by decide +kernel)))

theorem holds0_9 : Block.ok 20 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 333 3455) (Block.part data1_10 0 115))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 333 3455 (by decide +kernel)) (Block.ok.part holds1_10 0 115 (by decide +kernel)))

theorem holds0_8 : Block.ok 20 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 712 3076) (Block.part data1_9 0 333))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 712 3076 (by decide +kernel)) (Block.ok.part holds1_9 0 333 (by decide +kernel)))

theorem holds0_7 : Block.ok 20 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 866 2922) (Block.part data1_8 0 712))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 866 2922 (by decide +kernel)) (Block.ok.part holds1_8 0 712 (by decide +kernel)))

theorem holds0_6 : Block.ok 20 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 481 3307) (Block.part data1_7 0 866))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 481 3307 (by decide +kernel)) (Block.ok.part holds1_7 0 866 (by decide +kernel)))

theorem holds0_5 : Block.ok 20 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 213 3576) (Block.part data1_6 0 481))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 213 3576 (by decide +kernel)) (Block.ok.part holds1_6 0 481 (by decide +kernel)))

theorem holds0_4 : Block.ok 20 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 89 3699) (Block.part data1_5 0 213))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 89 3699 (by decide +kernel)) (Block.ok.part holds1_5 0 213 (by decide +kernel)))

theorem holds0_3 : Block.ok 20 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 75 3713) (Block.part data1_4 0 89))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 75 3713 (by decide +kernel)) (Block.ok.part holds1_4 0 89 (by decide +kernel)))

theorem holds0_2 : Block.ok 20 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3780 8) (Block.add data1_2 (Block.part data1_3 0 75)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3780 8 (by decide +kernel)) (Block.ok.add holds1_2 (Block.ok.part holds1_3 0 75 (by decide +kernel))))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.part data1_1 14 3766)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 14 3766 (by decide +kernel))

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 14))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 14 (by decide +kernel)))
