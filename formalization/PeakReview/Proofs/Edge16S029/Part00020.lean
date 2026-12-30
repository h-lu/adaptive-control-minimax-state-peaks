module

public import PeakReview.Proofs.Edge16S029.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,269 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_27 61 3908) (Block.part data24_28 0 726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_27 61 3908 (by decide +kernel)) (Block.ok.part holds24_28 0 726 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_25 3300 669) (Block.add data24_26 (Block.part data24_27 0 61)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 3300 669 (by decide +kernel)) (Block.ok.add holds24_26 (Block.ok.part holds24_27 0 61 (by decide +kernel))))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_24 2612 1358) (Block.part data24_25 0 3300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 2612 1358 (by decide +kernel)) (Block.ok.part holds24_25 0 3300 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_23 1871 2098) (Block.part data24_24 0 2612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 1871 2098 (by decide +kernel)) (Block.ok.part holds24_24 0 2612 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_22 1271 2698) (Block.part data24_23 0 1871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 1271 2698 (by decide +kernel)) (Block.ok.part holds24_23 0 1871 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_21 726 3243) (Block.part data24_22 0 1271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 726 3243 (by decide +kernel)) (Block.ok.part holds24_22 0 1271 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_20 228 3742) (Block.part data24_21 0 726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 228 3742 (by decide +kernel)) (Block.ok.part holds24_21 0 726 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_18 3594 375) (Block.add data24_19 (Block.part data24_20 0 228)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 3594 375 (by decide +kernel)) (Block.ok.add holds24_19 (Block.ok.part holds24_20 0 228 (by decide +kernel))))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_17 2994 975) (Block.part data24_18 0 3594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 2994 975 (by decide +kernel)) (Block.ok.part holds24_18 0 3594 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_16 2416 1554) (Block.part data24_17 0 2994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 2416 1554 (by decide +kernel)) (Block.ok.part holds24_17 0 2994 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_15 1829 2140) (Block.part data24_16 0 2416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 1829 2140 (by decide +kernel)) (Block.ok.part holds24_16 0 2416 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_14 1395 2574) (Block.part data24_15 0 1829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 1395 2574 (by decide +kernel)) (Block.ok.part holds24_15 0 1829 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_13 970 2999) (Block.part data24_14 0 1395))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 970 2999 (by decide +kernel)) (Block.ok.part holds24_14 0 1395 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_12 522 3448) (Block.part data24_13 0 970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 522 3448 (by decide +kernel)) (Block.ok.part holds24_13 0 970 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_10 3869 100) (Block.add data24_11 (Block.part data24_12 0 522)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 3869 100 (by decide +kernel)) (Block.ok.add holds24_11 (Block.ok.part holds24_12 0 522 (by decide +kernel))))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_9 3605 364) (Block.part data24_10 0 3869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 3605 364 (by decide +kernel)) (Block.ok.part holds24_10 0 3869 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_8 3381 589) (Block.part data24_9 0 3605))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 3381 589 (by decide +kernel)) (Block.ok.part holds24_9 0 3605 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_7 3271 698) (Block.part data24_8 0 3381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 3271 698 (by decide +kernel)) (Block.ok.part holds24_8 0 3381 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_6 3406 563) (Block.part data24_7 0 3271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 3406 563 (by decide +kernel)) (Block.ok.part holds24_7 0 3271 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_5 3621 348) (Block.part data24_6 0 3406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 3621 348 (by decide +kernel)) (Block.ok.part holds24_6 0 3406 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.part data24_5 10 3611)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_5 10 3611 (by decide +kernel))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_4 28 3942) (Block.part data24_5 0 10))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 28 3942 (by decide +kernel)) (Block.ok.part holds24_5 0 10 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_3 208 3761) (Block.part data24_4 0 28))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 208 3761 (by decide +kernel)) (Block.ok.part holds24_4 0 28 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_2 239 3730) (Block.part data24_3 0 208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 239 3730 (by decide +kernel)) (Block.ok.part holds24_3 0 208 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_1 227 3742) (Block.part data24_2 0 239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 227 3742 (by decide +kernel)) (Block.ok.part holds24_2 0 239 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 227 (by decide +kernel)))

theorem holds22_53 : Block.ok 16 data22_53 :=
  Block.pass (b := (Block.part data23_52 689 3270)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_52 689 3270 (by decide +kernel))

theorem holds22_52 : Block.ok 16 data22_52 :=
  Block.pass (b := (Block.add (Block.part data23_51 1209 2750) (Block.part data23_52 0 689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_51 1209 2750 (by decide +kernel)) (Block.ok.part holds23_52 0 689 (by decide +kernel)))

theorem holds22_51 : Block.ok 16 data22_51 :=
  Block.pass (b := (Block.add (Block.part data23_50 1641 2317) (Block.part data23_51 0 1209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_50 1641 2317 (by decide +kernel)) (Block.ok.part holds23_51 0 1209 (by decide +kernel)))

theorem holds22_50 : Block.ok 16 data22_50 :=
  Block.pass (b := (Block.add (Block.part data23_49 1852 2107) (Block.part data23_50 0 1641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_49 1852 2107 (by decide +kernel)) (Block.ok.part holds23_50 0 1641 (by decide +kernel)))

theorem holds22_49 : Block.ok 16 data22_49 :=
  Block.pass (b := (Block.add (Block.part data23_48 1894 2064) (Block.part data23_49 0 1852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_48 1894 2064 (by decide +kernel)) (Block.ok.part holds23_49 0 1852 (by decide +kernel)))

theorem holds22_48 : Block.ok 16 data22_48 :=
  Block.pass (b := (Block.add (Block.part data23_47 2126 1833) (Block.part data23_48 0 1894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_47 2126 1833 (by decide +kernel)) (Block.ok.part holds23_48 0 1894 (by decide +kernel)))

theorem holds22_47 : Block.ok 16 data22_47 :=
  Block.pass (b := (Block.add (Block.part data23_46 2443 1516) (Block.part data23_47 0 2126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_46 2443 1516 (by decide +kernel)) (Block.ok.part holds23_47 0 2126 (by decide +kernel)))

theorem holds22_46 : Block.ok 16 data22_46 :=
  Block.pass (b := (Block.add (Block.part data23_45 2549 1409) (Block.part data23_46 0 2443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_45 2549 1409 (by decide +kernel)) (Block.ok.part holds23_46 0 2443 (by decide +kernel)))

theorem holds22_45 : Block.ok 16 data22_45 :=
  Block.pass (b := (Block.add (Block.part data23_44 2843 1116) (Block.part data23_45 0 2549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_44 2843 1116 (by decide +kernel)) (Block.ok.part holds23_45 0 2549 (by decide +kernel)))

theorem holds22_44 : Block.ok 16 data22_44 :=
  Block.pass (b := (Block.add (Block.part data23_43 2886 1072) (Block.part data23_44 0 2843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_43 2886 1072 (by decide +kernel)) (Block.ok.part holds23_44 0 2843 (by decide +kernel)))

theorem holds22_43 : Block.ok 16 data22_43 :=
  Block.pass (b := (Block.add (Block.part data23_42 2947 1012) (Block.part data23_43 0 2886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_42 2947 1012 (by decide +kernel)) (Block.ok.part holds23_43 0 2886 (by decide +kernel)))

theorem holds22_42 : Block.ok 16 data22_42 :=
  Block.pass (b := (Block.add (Block.part data23_41 2908 1051) (Block.part data23_42 0 2947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_41 2908 1051 (by decide +kernel)) (Block.ok.part holds23_42 0 2947 (by decide +kernel)))

theorem holds22_41 : Block.ok 16 data22_41 :=
  Block.pass (b := (Block.add (Block.part data23_40 2943 1015) (Block.part data23_41 0 2908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_40 2943 1015 (by decide +kernel)) (Block.ok.part holds23_41 0 2908 (by decide +kernel)))

theorem holds22_40 : Block.ok 16 data22_40 :=
  Block.pass (b := (Block.add (Block.part data23_39 3014 945) (Block.part data23_40 0 2943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_39 3014 945 (by decide +kernel)) (Block.ok.part holds23_40 0 2943 (by decide +kernel)))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.add (Block.part data23_38 3113 845) (Block.part data23_39 0 3014))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_38 3113 845 (by decide +kernel)) (Block.ok.part holds23_39 0 3014 (by decide +kernel)))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part data23_37 3056 903) (Block.part data23_38 0 3113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_37 3056 903 (by decide +kernel)) (Block.ok.part holds23_38 0 3113 (by decide +kernel)))
