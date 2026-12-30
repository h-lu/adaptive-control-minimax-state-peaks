module

public import PeakReview.Proofs.Edge16S096S005.Part00013

/-! Terminal root 16. The kernel checks every transition on 84,026 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_11 1432 2588) (Block.part data2_12 0 2495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 1432 2588 (by decide +kernel)) (Block.ok.part holds2_12 0 2495 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_10 200 3820) (Block.part data2_11 0 1432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 200 3820 (by decide +kernel)) (Block.ok.part holds2_11 0 1432 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_8 3187 833) (Block.add data2_9 (Block.part data2_10 0 200)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 3187 833 (by decide +kernel)) (Block.ok.add holds2_9 (Block.ok.part holds2_10 0 200 (by decide +kernel))))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_7 2058 1962) (Block.part data2_8 0 3187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 2058 1962 (by decide +kernel)) (Block.ok.part holds2_8 0 3187 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_6 1003 3017) (Block.part data2_7 0 2058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1003 3017 (by decide +kernel)) (Block.ok.part holds2_7 0 2058 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 3883 136) (Block.add data2_5 (Block.part data2_6 0 1003)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 3883 136 (by decide +kernel)) (Block.ok.add holds2_5 (Block.ok.part holds2_6 0 1003 (by decide +kernel))))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 2986 1034) (Block.part data2_4 0 3883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2986 1034 (by decide +kernel)) (Block.ok.part holds2_4 0 3883 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 2054 1966) (Block.part data2_3 0 2986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2054 1966 (by decide +kernel)) (Block.ok.part holds2_3 0 2986 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 1060 2960) (Block.part data2_2 0 2054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 1060 2960 (by decide +kernel)) (Block.ok.part holds2_2 0 2054 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 1060))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 1060 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_13 2417 1582) data1_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_13 2417 1582 (by decide +kernel)) holds1_14)

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_12 820 3179) (Block.part data1_13 0 2417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 820 3179 (by decide +kernel)) (Block.ok.part holds1_13 0 2417 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_10 3299 700) (Block.add data1_11 (Block.part data1_12 0 820)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 3299 700 (by decide +kernel)) (Block.ok.add holds1_11 (Block.ok.part holds1_12 0 820 (by decide +kernel))))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_9 1855 2144) (Block.part data1_10 0 3299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 1855 2144 (by decide +kernel)) (Block.ok.part holds1_10 0 3299 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_8 377 3622) (Block.part data1_9 0 1855))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 377 3622 (by decide +kernel)) (Block.ok.part holds1_9 0 1855 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_6 2813 1186) (Block.add data1_7 (Block.part data1_8 0 377)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2813 1186 (by decide +kernel)) (Block.ok.add holds1_7 (Block.ok.part holds1_8 0 377 (by decide +kernel))))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_5 1503 2496) (Block.part data1_6 0 2813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1503 2496 (by decide +kernel)) (Block.ok.part holds1_6 0 2813 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_4 90 3909) (Block.part data1_5 0 1503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 90 3909 (by decide +kernel)) (Block.ok.part holds1_5 0 1503 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 2751 1248) (Block.add data1_3 (Block.part data1_4 0 90)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 2751 1248 (by decide +kernel)) (Block.ok.add holds1_3 (Block.ok.part holds1_4 0 90 (by decide +kernel))))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 1344 2655) (Block.part data1_2 0 2751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 1344 2655 (by decide +kernel)) (Block.ok.part holds1_2 0 2751 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 1344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 1344 (by decide +kernel)))
