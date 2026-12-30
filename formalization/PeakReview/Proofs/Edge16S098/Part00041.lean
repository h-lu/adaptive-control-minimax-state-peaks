module

public import PeakReview.Proofs.Edge16S098.Part00034

/-! Terminal root 16. The kernel checks every transition on 168,129 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S098
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_34 3816 134) (Block.part data22_35 0 3894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 3816 134 (by decide +kernel)) (Block.ok.part holds22_35 0 3894 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_33 3843 107) (Block.part data22_34 0 3816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 3843 107 (by decide +kernel)) (Block.ok.part holds22_34 0 3816 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.part data22_33 3 3840)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_33 3 3840 (by decide +kernel))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_32 200 3749) (Block.part data22_33 0 3))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 200 3749 (by decide +kernel)) (Block.ok.part holds22_33 0 3 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_31 370 3580) (Block.part data22_32 0 200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 370 3580 (by decide +kernel)) (Block.ok.part holds22_32 0 200 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_30 480 3469) (Block.part data22_31 0 370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 480 3469 (by decide +kernel)) (Block.ok.part holds22_31 0 370 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_29 546 3404) (Block.part data22_30 0 480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 546 3404 (by decide +kernel)) (Block.ok.part holds22_30 0 480 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_28 452 3498) (Block.part data22_29 0 546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 452 3498 (by decide +kernel)) (Block.ok.part holds22_29 0 546 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_27 486 3463) (Block.part data22_28 0 452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 486 3463 (by decide +kernel)) (Block.ok.part holds22_28 0 452 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_26 545 3405) (Block.part data22_27 0 486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 545 3405 (by decide +kernel)) (Block.ok.part holds22_27 0 486 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_25 791 3158) (Block.part data22_26 0 545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 791 3158 (by decide +kernel)) (Block.ok.part holds22_26 0 545 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_24 883 3067) (Block.part data22_25 0 791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 883 3067 (by decide +kernel)) (Block.ok.part holds22_25 0 791 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_23 921 3029) (Block.part data22_24 0 883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 921 3029 (by decide +kernel)) (Block.ok.part holds22_24 0 883 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_22 1124 2825) (Block.part data22_23 0 921))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 1124 2825 (by decide +kernel)) (Block.ok.part holds22_23 0 921 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_21 1397 2553) (Block.part data22_22 0 1124))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 1397 2553 (by decide +kernel)) (Block.ok.part holds22_22 0 1124 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_20 1829 2120) (Block.part data22_21 0 1397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 1829 2120 (by decide +kernel)) (Block.ok.part holds22_21 0 1397 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_19 2205 1745) (Block.part data22_20 0 1829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 2205 1745 (by decide +kernel)) (Block.ok.part holds22_20 0 1829 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_18 2538 1412) (Block.part data22_19 0 2205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 2538 1412 (by decide +kernel)) (Block.ok.part holds22_19 0 2205 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_17 2987 962) (Block.part data22_18 0 2538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 2987 962 (by decide +kernel)) (Block.ok.part holds22_18 0 2538 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_16 3347 603) (Block.part data22_17 0 2987))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 3347 603 (by decide +kernel)) (Block.ok.part holds22_17 0 2987 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_15 3711 238) (Block.part data22_16 0 3347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 3711 238 (by decide +kernel)) (Block.ok.part holds22_16 0 3347 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.part data22_15 122 3589)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_15 122 3589 (by decide +kernel))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_14 336 3614) (Block.part data22_15 0 122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 336 3614 (by decide +kernel)) (Block.ok.part holds22_15 0 122 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_13 826 3124) (Block.part data22_14 0 336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 826 3124 (by decide +kernel)) (Block.ok.part holds22_14 0 336 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_12 1479 2470) (Block.part data22_13 0 826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 1479 2470 (by decide +kernel)) (Block.ok.part holds22_13 0 826 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_11 2038 1912) (Block.part data22_12 0 1479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 2038 1912 (by decide +kernel)) (Block.ok.part holds22_12 0 1479 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_10 2582 1367) (Block.part data22_11 0 2038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 2582 1367 (by decide +kernel)) (Block.ok.part holds22_11 0 2038 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_9 2943 1007) (Block.part data22_10 0 2582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 2943 1007 (by decide +kernel)) (Block.ok.part holds22_10 0 2582 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_8 3401 549) (Block.part data22_9 0 2943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 3401 549 (by decide +kernel)) (Block.ok.part holds22_9 0 2943 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_7 3914 35) (Block.part data22_8 0 3401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 3914 35 (by decide +kernel)) (Block.ok.part holds22_8 0 3401 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.part data22_7 590 3324)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 590 3324 (by decide +kernel))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 1146 2804) (Block.part data22_7 0 590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1146 2804 (by decide +kernel)) (Block.ok.part holds22_7 0 590 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 1494 2455) (Block.part data22_6 0 1146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1494 2455 (by decide +kernel)) (Block.ok.part holds22_6 0 1146 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 1845 2105) (Block.part data22_5 0 1494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1845 2105 (by decide +kernel)) (Block.ok.part holds22_5 0 1494 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 2364 1586) (Block.part data22_4 0 1845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2364 1586 (by decide +kernel)) (Block.ok.part holds22_4 0 1845 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 2763 1186) (Block.part data22_3 0 2364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2763 1186 (by decide +kernel)) (Block.ok.part holds22_3 0 2364 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 3050 900) (Block.part data22_2 0 2763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3050 900 (by decide +kernel)) (Block.ok.part holds22_2 0 2763 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3367 582) (Block.part data22_1 0 3050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3367 582 (by decide +kernel)) (Block.ok.part holds22_1 0 3050 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3367)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3367 (by decide +kernel))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_41 3491 510) data21_42)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 3491 510 (by decide +kernel)) holds21_42)

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_40 2971 1030) (Block.part data21_41 0 3491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 2971 1030 (by decide +kernel)) (Block.ok.part holds21_41 0 3491 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_39 2456 1545) (Block.part data21_40 0 2971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 2456 1545 (by decide +kernel)) (Block.ok.part holds21_40 0 2971 (by decide +kernel)))
