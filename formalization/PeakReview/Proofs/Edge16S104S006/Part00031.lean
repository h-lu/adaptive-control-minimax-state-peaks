module

public import PeakReview.Proofs.Edge16S104S006.Part00027

/-! Terminal root 16. The kernel checks every transition on 78,867 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 2448 1497) (Block.part data2_8 0 2849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 2448 1497 (by decide +kernel)) (Block.ok.part holds2_8 0 2849 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 2069 1876) (Block.part data2_7 0 2448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 2069 1876 (by decide +kernel)) (Block.ok.part holds2_7 0 2448 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 1604 2341) (Block.part data2_6 0 2069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1604 2341 (by decide +kernel)) (Block.ok.part holds2_6 0 2069 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 1246 2699) (Block.part data2_5 0 1604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1246 2699 (by decide +kernel)) (Block.ok.part holds2_5 0 1604 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 906 3039) (Block.part data2_4 0 1246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 906 3039 (by decide +kernel)) (Block.ok.part holds2_4 0 1246 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 583 3362) (Block.part data2_3 0 906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 583 3362 (by decide +kernel)) (Block.ok.part holds2_3 0 906 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 295 3650) (Block.part data2_2 0 583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 295 3650 (by decide +kernel)) (Block.ok.part holds2_2 0 583 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 295))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 295 (by decide +kernel)))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_13 3154 625) data1_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_13 3154 625 (by decide +kernel)) holds1_14)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_12 2502 1277) (Block.part data1_13 0 3154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 2502 1277 (by decide +kernel)) (Block.ok.part holds1_13 0 3154 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_11 1993 1786) (Block.part data1_12 0 2502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 1993 1786 (by decide +kernel)) (Block.ok.part holds1_12 0 2502 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_10 1416 2363) (Block.part data1_11 0 1993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 1416 2363 (by decide +kernel)) (Block.ok.part holds1_11 0 1993 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_9 854 2925) (Block.part data1_10 0 1416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 854 2925 (by decide +kernel)) (Block.ok.part holds1_10 0 1416 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_8 342 3437) (Block.part data1_9 0 854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 342 3437 (by decide +kernel)) (Block.ok.part holds1_9 0 854 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 3573 206) (Block.add data1_7 (Block.part data1_8 0 342)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 3573 206 (by decide +kernel)) (Block.ok.add holds1_7 (Block.ok.part holds1_8 0 342 (by decide +kernel))))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 3072 707) (Block.part data1_6 0 3573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3072 707 (by decide +kernel)) (Block.ok.part holds1_6 0 3573 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 2420 1359) (Block.part data1_5 0 3072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2420 1359 (by decide +kernel)) (Block.ok.part holds1_5 0 3072 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 1853 1926) (Block.part data1_4 0 2420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 1853 1926 (by decide +kernel)) (Block.ok.part holds1_4 0 2420 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 1196 2583) (Block.part data1_3 0 1853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1196 2583 (by decide +kernel)) (Block.ok.part holds1_3 0 1853 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 599 3180) (Block.part data1_2 0 1196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 599 3180 (by decide +kernel)) (Block.ok.part holds1_2 0 1196 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 599 (by decide +kernel)))
