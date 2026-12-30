module

public import PeakReview.Proofs.Edge16S101S008.Part00048

/-! Terminal root 16. The kernel checks every transition on 78,664 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 123 3704) (Block.part data2_7 0 89))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 123 3704 (by decide +kernel)) (Block.ok.part holds2_7 0 89 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 197 3631) (Block.part data2_6 0 123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 197 3631 (by decide +kernel)) (Block.ok.part holds2_6 0 123 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 290 3537) (Block.part data2_5 0 197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 290 3537 (by decide +kernel)) (Block.ok.part holds2_5 0 197 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 227 3600) (Block.part data2_4 0 290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 227 3600 (by decide +kernel)) (Block.ok.part holds2_4 0 290 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 60 3768) (Block.part data2_3 0 227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 60 3768 (by decide +kernel)) (Block.ok.part holds2_3 0 227 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3767 60) (Block.add data2_1 (Block.part data2_2 0 60)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3767 60 (by decide +kernel)) (Block.ok.add holds2_1 (Block.ok.part holds2_2 0 60 (by decide +kernel))))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3767)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3767 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_12 3661 204) data1_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 3661 204 (by decide +kernel)) holds1_13)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_11 3488 377) (Block.part data1_12 0 3661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 3488 377 (by decide +kernel)) (Block.ok.part holds1_12 0 3661 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_10 3216 648) (Block.part data1_11 0 3488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 3216 648 (by decide +kernel)) (Block.ok.part holds1_11 0 3488 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 2933 932) (Block.part data1_10 0 3216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 2933 932 (by decide +kernel)) (Block.ok.part holds1_10 0 3216 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 2665 1200) (Block.part data1_9 0 2933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 2665 1200 (by decide +kernel)) (Block.ok.part holds1_9 0 2933 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 2360 1504) (Block.part data1_8 0 2665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 2360 1504 (by decide +kernel)) (Block.ok.part holds1_8 0 2665 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 1999 1866) (Block.part data1_7 0 2360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1999 1866 (by decide +kernel)) (Block.ok.part holds1_7 0 2360 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 1572 2293) (Block.part data1_6 0 1999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1572 2293 (by decide +kernel)) (Block.ok.part holds1_6 0 1999 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 1242 2623) (Block.part data1_5 0 1572))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1242 2623 (by decide +kernel)) (Block.ok.part holds1_5 0 1572 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 895 2969) (Block.part data1_4 0 1242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 895 2969 (by decide +kernel)) (Block.ok.part holds1_4 0 1242 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 586 3279) (Block.part data1_3 0 895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 586 3279 (by decide +kernel)) (Block.ok.part holds1_3 0 895 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 266 3599) (Block.part data1_2 0 586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 266 3599 (by decide +kernel)) (Block.ok.part holds1_2 0 586 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 266 (by decide +kernel)))
