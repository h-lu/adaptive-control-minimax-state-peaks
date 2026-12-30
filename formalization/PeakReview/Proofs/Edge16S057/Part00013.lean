module

public import PeakReview.Proofs.Edge16S057.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,258 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S057
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 2604 1267) (Block.part data22_3 0 1411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2604 1267 (by decide +kernel)) (Block.ok.part holds22_3 0 1411 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 3779 93) (Block.part data22_2 0 2604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3779 93 (by decide +kernel)) (Block.ok.part holds22_2 0 2604 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 1222 2557)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 1222 2557 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2593 1278) (Block.part data22_1 0 1222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2593 1278 (by decide +kernel)) (Block.ok.part holds22_1 0 1222 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2593)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2593 (by decide +kernel))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.part data21_14 2004 1983)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_14 2004 1983 (by decide +kernel))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_13 3783 204) (Block.part data21_14 0 2004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 3783 204 (by decide +kernel)) (Block.ok.part holds21_14 0 2004 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.part data21_13 1359 2424)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_13 1359 2424 (by decide +kernel))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_12 2841 1145) (Block.part data21_13 0 1359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 2841 1145 (by decide +kernel)) (Block.ok.part holds21_13 0 1359 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.part data21_12 230 2611)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_12 230 2611 (by decide +kernel))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_11 1521 2466) (Block.part data21_12 0 230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 1521 2466 (by decide +kernel)) (Block.ok.part holds21_12 0 230 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_10 2720 1267) (Block.part data21_11 0 1521))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2720 1267 (by decide +kernel)) (Block.ok.part holds21_11 0 1521 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_9 3872 114) (Block.part data21_10 0 2720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3872 114 (by decide +kernel)) (Block.ok.part holds21_10 0 2720 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.part data21_9 1109 2763)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_9 1109 2763 (by decide +kernel))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_8 2340 1647) (Block.part data21_9 0 1109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 2340 1647 (by decide +kernel)) (Block.ok.part holds21_9 0 1109 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_7 3730 257) (Block.part data21_8 0 2340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 3730 257 (by decide +kernel)) (Block.ok.part holds21_8 0 2340 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.part data21_7 1073 2657)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_7 1073 2657 (by decide +kernel))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_6 2248 1738) (Block.part data21_7 0 1073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2248 1738 (by decide +kernel)) (Block.ok.part holds21_7 0 1073 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_5 3501 486) (Block.part data21_6 0 2248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3501 486 (by decide +kernel)) (Block.ok.part holds21_6 0 2248 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.part data21_5 969 2532)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 969 2532 (by decide +kernel))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_4 2459 1528) (Block.part data21_5 0 969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2459 1528 (by decide +kernel)) (Block.ok.part holds21_5 0 969 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_3 3944 42) (Block.part data21_4 0 2459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3944 42 (by decide +kernel)) (Block.ok.part holds21_4 0 2459 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.part data21_3 1484 2460)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 1484 2460 (by decide +kernel))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 2767 1220) (Block.part data21_3 0 1484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2767 1220 (by decide +kernel)) (Block.ok.part holds21_3 0 1484 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.part data21_2 103 2664)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 103 2664 (by decide +kernel))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 1449 2538) (Block.part data21_2 0 103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 1449 2538 (by decide +kernel)) (Block.ok.part holds21_2 0 103 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2697 1289) (Block.part data21_1 0 1449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2697 1289 (by decide +kernel)) (Block.ok.part holds21_1 0 1449 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2697)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2697 (by decide +kernel))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.part data20_22 484 3442)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_22 484 3442 (by decide +kernel))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_21 1119 2807) (Block.part data20_22 0 484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 1119 2807 (by decide +kernel)) (Block.ok.part holds20_22 0 484 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_20 1649 2277) (Block.part data20_21 0 1119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 1649 2277 (by decide +kernel)) (Block.ok.part holds20_21 0 1119 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_19 2105 1821) (Block.part data20_20 0 1649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 2105 1821 (by decide +kernel)) (Block.ok.part holds20_20 0 1649 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_18 2483 1442) (Block.part data20_19 0 2105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 2483 1442 (by decide +kernel)) (Block.ok.part holds20_19 0 2105 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_17 3122 804) (Block.part data20_18 0 2483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 3122 804 (by decide +kernel)) (Block.ok.part holds20_18 0 2483 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_16 3733 193) (Block.part data20_17 0 3122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 3733 193 (by decide +kernel)) (Block.ok.part holds20_17 0 3122 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.part data20_16 314 3419)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_16 314 3419 (by decide +kernel))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_15 856 3070) (Block.part data20_16 0 314))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 856 3070 (by decide +kernel)) (Block.ok.part holds20_16 0 314 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_14 1567 2359) (Block.part data20_15 0 856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 1567 2359 (by decide +kernel)) (Block.ok.part holds20_15 0 856 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_13 2359 1566) (Block.part data20_14 0 1567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2359 1566 (by decide +kernel)) (Block.ok.part holds20_14 0 1567 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_12 3325 601) (Block.part data20_13 0 2359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 3325 601 (by decide +kernel)) (Block.ok.part holds20_13 0 2359 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.part data20_12 294 3031)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_12 294 3031 (by decide +kernel))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_11 1128 2798) (Block.part data20_12 0 294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1128 2798 (by decide +kernel)) (Block.ok.part holds20_12 0 294 (by decide +kernel)))
