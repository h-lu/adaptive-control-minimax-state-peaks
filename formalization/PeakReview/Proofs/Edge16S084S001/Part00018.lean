module

public import PeakReview.Proofs.Edge16S084S001.Part00013

/-! Terminal root 16. The kernel checks every transition on 94,991 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_11 3050 877) (Block.part data2_12 0 3454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 3050 877 (by decide +kernel)) (Block.ok.part holds2_12 0 3454 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_10 2423 1504) (Block.part data2_11 0 3050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 2423 1504 (by decide +kernel)) (Block.ok.part holds2_11 0 3050 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_9 2184 1744) (Block.part data2_10 0 2423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 2184 1744 (by decide +kernel)) (Block.ok.part holds2_10 0 2423 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 1968 1959) (Block.part data2_9 0 2184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 1968 1959 (by decide +kernel)) (Block.ok.part holds2_9 0 2184 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 1834 2093) (Block.part data2_8 0 1968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1834 2093 (by decide +kernel)) (Block.ok.part holds2_8 0 1968 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 1603 2324) (Block.part data2_7 0 1834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1603 2324 (by decide +kernel)) (Block.ok.part holds2_7 0 1834 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 1453 2474) (Block.part data2_6 0 1603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1453 2474 (by decide +kernel)) (Block.ok.part holds2_6 0 1603 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 1301 2627) (Block.part data2_5 0 1453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1301 2627 (by decide +kernel)) (Block.ok.part holds2_5 0 1453 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 906 3021) (Block.part data2_4 0 1301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 906 3021 (by decide +kernel)) (Block.ok.part holds2_4 0 1301 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 585 3342) (Block.part data2_3 0 906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 585 3342 (by decide +kernel)) (Block.ok.part holds2_3 0 906 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 90 3837) (Block.part data2_2 0 585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 90 3837 (by decide +kernel)) (Block.ok.part holds2_2 0 585 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 90))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 90 (by decide +kernel)))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_12 46 3723)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_12 46 3723 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_10 3736 33) (Block.add data1_11 (Block.part data1_12 0 46)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 3736 33 (by decide +kernel)) (Block.ok.add holds1_11 (Block.ok.part holds1_12 0 46 (by decide +kernel))))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 3717 52) (Block.part data1_10 0 3736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 3717 52 (by decide +kernel)) (Block.ok.part holds1_10 0 3736 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 3624 145) (Block.part data1_9 0 3717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 3624 145 (by decide +kernel)) (Block.ok.part holds1_9 0 3717 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 3515 254) (Block.part data1_8 0 3624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 3515 254 (by decide +kernel)) (Block.ok.part holds1_8 0 3624 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 3391 377) (Block.part data1_7 0 3515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 3391 377 (by decide +kernel)) (Block.ok.part holds1_7 0 3515 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 3462 307) (Block.part data1_6 0 3391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3462 307 (by decide +kernel)) (Block.ok.part holds1_6 0 3391 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 3576 193) (Block.part data1_5 0 3462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3576 193 (by decide +kernel)) (Block.ok.part holds1_5 0 3462 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 3615 154) (Block.part data1_4 0 3576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3615 154 (by decide +kernel)) (Block.ok.part holds1_4 0 3576 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 3673 96) (Block.part data1_3 0 3615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3673 96 (by decide +kernel)) (Block.ok.part holds1_3 0 3615 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3757 12) (Block.part data1_2 0 3673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3757 12 (by decide +kernel)) (Block.ok.part holds1_2 0 3673 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3723 45) (Block.part data1_1 0 3757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3723 45 (by decide +kernel)) (Block.ok.part holds1_1 0 3757 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3723)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3723 (by decide +kernel))
