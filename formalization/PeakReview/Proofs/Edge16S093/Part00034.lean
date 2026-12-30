module

public import PeakReview.Proofs.Edge16S093.Part00027

/-! Terminal root 16. The kernel checks every transition on 165,227 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S093
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part data24_27 133 3803) (Block.part data24_28 0 1157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_27 133 3803 (by decide +kernel)) (Block.ok.part holds24_28 0 1157 (by decide +kernel)))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_25 3140 796) (Block.add data24_26 (Block.part data24_27 0 133)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 3140 796 (by decide +kernel)) (Block.ok.add holds24_26 (Block.ok.part holds24_27 0 133 (by decide +kernel))))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_24 2147 1790) (Block.part data24_25 0 3140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 2147 1790 (by decide +kernel)) (Block.ok.part holds24_25 0 3140 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_23 1106 2830) (Block.part data24_24 0 2147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 1106 2830 (by decide +kernel)) (Block.ok.part holds24_24 0 2147 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_22 156 3780) (Block.part data24_23 0 1106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 156 3780 (by decide +kernel)) (Block.ok.part holds24_23 0 1106 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_20 3078 859) (Block.add data24_21 (Block.part data24_22 0 156)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 3078 859 (by decide +kernel)) (Block.ok.add holds24_21 (Block.ok.part holds24_22 0 156 (by decide +kernel))))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_19 2225 1711) (Block.part data24_20 0 3078))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 2225 1711 (by decide +kernel)) (Block.ok.part holds24_20 0 3078 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_18 1400 2536) (Block.part data24_19 0 2225))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 1400 2536 (by decide +kernel)) (Block.ok.part holds24_19 0 2225 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_17 751 3185) (Block.part data24_18 0 1400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 751 3185 (by decide +kernel)) (Block.ok.part holds24_18 0 1400 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_16 402 3535) (Block.part data24_17 0 751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 402 3535 (by decide +kernel)) (Block.ok.part holds24_17 0 751 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_15 151 3785) (Block.part data24_16 0 402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 151 3785 (by decide +kernel)) (Block.ok.part holds24_16 0 402 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_13 3825 111) (Block.add data24_14 (Block.part data24_15 0 151)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 3825 111 (by decide +kernel)) (Block.ok.add holds24_14 (Block.ok.part holds24_15 0 151 (by decide +kernel))))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_12 3645 292) (Block.part data24_13 0 3825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 3645 292 (by decide +kernel)) (Block.ok.part holds24_13 0 3825 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_11 3403 533) (Block.part data24_12 0 3645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 3403 533 (by decide +kernel)) (Block.ok.part holds24_12 0 3645 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_10 3121 815) (Block.part data24_11 0 3403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 3121 815 (by decide +kernel)) (Block.ok.part holds24_11 0 3403 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_9 3124 812) (Block.part data24_10 0 3121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 3124 812 (by decide +kernel)) (Block.ok.part holds24_10 0 3121 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_8 3189 748) (Block.part data24_9 0 3124))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 3189 748 (by decide +kernel)) (Block.ok.part holds24_9 0 3124 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_7 3282 654) (Block.part data24_8 0 3189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 3282 654 (by decide +kernel)) (Block.ok.part holds24_8 0 3189 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_6 3423 513) (Block.part data24_7 0 3282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 3423 513 (by decide +kernel)) (Block.ok.part holds24_7 0 3282 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_5 3451 485) (Block.part data24_6 0 3423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 3451 485 (by decide +kernel)) (Block.ok.part holds24_6 0 3423 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_4 3713 224) (Block.part data24_5 0 3451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 3713 224 (by decide +kernel)) (Block.ok.part holds24_5 0 3451 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.part data24_4 225 3488)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_4 225 3488 (by decide +kernel))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 689 3247) (Block.part data24_4 0 225))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 689 3247 (by decide +kernel)) (Block.ok.part holds24_4 0 225 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 999 2937) (Block.part data24_3 0 689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 999 2937 (by decide +kernel)) (Block.ok.part holds24_3 0 689 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 1580 2356) (Block.part data24_2 0 999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 1580 2356 (by decide +kernel)) (Block.ok.part holds24_2 0 999 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2615 1321) (Block.part data24_1 0 1580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2615 1321 (by decide +kernel)) (Block.ok.part holds24_1 0 1580 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2615)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2615 (by decide +kernel))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_35 2580 1351) data23_36)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_35 2580 1351 (by decide +kernel)) holds23_36)

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part data23_34 1492 2439) (Block.part data23_35 0 2580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_34 1492 2439 (by decide +kernel)) (Block.ok.part holds23_35 0 2580 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_33 292 3639) (Block.part data23_34 0 1492))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_33 292 3639 (by decide +kernel)) (Block.ok.part holds23_34 0 1492 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_31 2991 940) (Block.add data23_32 (Block.part data23_33 0 292)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 2991 940 (by decide +kernel)) (Block.ok.add holds23_32 (Block.ok.part holds23_33 0 292 (by decide +kernel))))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_30 1815 2116) (Block.part data23_31 0 2991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 1815 2116 (by decide +kernel)) (Block.ok.part holds23_31 0 2991 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_29 770 3161) (Block.part data23_30 0 1815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 770 3161 (by decide +kernel)) (Block.ok.part holds23_30 0 1815 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_27 3662 269) (Block.add data23_28 (Block.part data23_29 0 770)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 3662 269 (by decide +kernel)) (Block.ok.add holds23_28 (Block.ok.part holds23_29 0 770 (by decide +kernel))))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_26 2662 1269) (Block.part data23_27 0 3662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 2662 1269 (by decide +kernel)) (Block.ok.part holds23_27 0 3662 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_25 1740 2191) (Block.part data23_26 0 2662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 1740 2191 (by decide +kernel)) (Block.ok.part holds23_26 0 2662 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_24 912 3019) (Block.part data23_25 0 1740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 912 3019 (by decide +kernel)) (Block.ok.part holds23_25 0 1740 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_23 60 3871) (Block.part data23_24 0 912))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 60 3871 (by decide +kernel)) (Block.ok.part holds23_24 0 912 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_21 3039 892) (Block.add data23_22 (Block.part data23_23 0 60)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 3039 892 (by decide +kernel)) (Block.ok.add holds23_22 (Block.ok.part holds23_23 0 60 (by decide +kernel))))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_20 2140 1791) (Block.part data23_21 0 3039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 2140 1791 (by decide +kernel)) (Block.ok.part holds23_21 0 3039 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_19 1411 2520) (Block.part data23_20 0 2140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 1411 2520 (by decide +kernel)) (Block.ok.part holds23_20 0 2140 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_18 825 3106) (Block.part data23_19 0 1411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 825 3106 (by decide +kernel)) (Block.ok.part holds23_19 0 1411 (by decide +kernel)))
