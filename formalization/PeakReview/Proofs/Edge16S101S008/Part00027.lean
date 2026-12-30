module

public import PeakReview.Proofs.Edge16S101S008.Part00020

/-! Terminal root 16. The kernel checks every transition on 166,008 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_18 2262 1713) (Block.part data9_19 0 1615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_18 2262 1713 (by decide +kernel)) (Block.ok.part holds9_19 0 1615 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_17 2852 1122) (Block.part data9_18 0 2262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 2852 1122 (by decide +kernel)) (Block.ok.part holds9_18 0 2262 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.add (Block.part data9_16 3437 537) (Block.part data9_17 0 2852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 3437 537 (by decide +kernel)) (Block.ok.part holds9_17 0 2852 (by decide +kernel)))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.part data9_16 126 3311)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_16 126 3311 (by decide +kernel))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_15 773 3202) (Block.part data9_16 0 126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 773 3202 (by decide +kernel)) (Block.ok.part holds9_16 0 126 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_14 1347 2627) (Block.part data9_15 0 773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 1347 2627 (by decide +kernel)) (Block.ok.part holds9_15 0 773 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_13 1906 2069) (Block.part data9_14 0 1347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 1906 2069 (by decide +kernel)) (Block.ok.part holds9_14 0 1347 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_12 2477 1497) (Block.part data9_13 0 1906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 2477 1497 (by decide +kernel)) (Block.ok.part holds9_13 0 1906 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_11 2972 1003) (Block.part data9_12 0 2477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 2972 1003 (by decide +kernel)) (Block.ok.part holds9_12 0 2477 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_10 3387 587) (Block.part data9_11 0 2972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 3387 587 (by decide +kernel)) (Block.ok.part holds9_11 0 2972 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_9 3671 304) (Block.part data9_10 0 3387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 3671 304 (by decide +kernel)) (Block.ok.part holds9_10 0 3387 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_8 3918 56) (Block.part data9_9 0 3671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 3918 56 (by decide +kernel)) (Block.ok.part holds9_9 0 3671 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.part data9_8 141 3777)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 141 3777 (by decide +kernel))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_7 407 3567) (Block.part data9_8 0 141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 407 3567 (by decide +kernel)) (Block.ok.part holds9_8 0 141 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_6 859 3116) (Block.part data9_7 0 407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 859 3116 (by decide +kernel)) (Block.ok.part holds9_7 0 407 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_5 1340 2634) (Block.part data9_6 0 859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 1340 2634 (by decide +kernel)) (Block.ok.part holds9_6 0 859 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_4 1870 2105) (Block.part data9_5 0 1340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 1870 2105 (by decide +kernel)) (Block.ok.part holds9_5 0 1340 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_3 2357 1617) (Block.part data9_4 0 1870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2357 1617 (by decide +kernel)) (Block.ok.part holds9_4 0 1870 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_2 2795 1180) (Block.part data9_3 0 2357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2795 1180 (by decide +kernel)) (Block.ok.part holds9_3 0 2357 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 3118 856) (Block.part data9_2 0 2795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 3118 856 (by decide +kernel)) (Block.ok.part holds9_2 0 2795 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 3451 523) (Block.part data9_1 0 3118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 3451 523 (by decide +kernel)) (Block.ok.part holds9_1 0 3118 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 3451)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 3451 (by decide +kernel))

theorem holds7_35 : Block.ok 16 data7_35 :=
  Block.pass (b := (Block.add (Block.part data8_36 3478 459) data8_37)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_36 3478 459 (by decide +kernel)) holds8_37)

theorem holds7_34 : Block.ok 16 data7_34 :=
  Block.pass (b := (Block.add (Block.part data8_35 2968 969) (Block.part data8_36 0 3478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_35 2968 969 (by decide +kernel)) (Block.ok.part holds8_36 0 3478 (by decide +kernel)))

theorem holds7_33 : Block.ok 16 data7_33 :=
  Block.pass (b := (Block.add (Block.part data8_34 2524 1413) (Block.part data8_35 0 2968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_34 2524 1413 (by decide +kernel)) (Block.ok.part holds8_35 0 2968 (by decide +kernel)))

theorem holds7_32 : Block.ok 16 data7_32 :=
  Block.pass (b := (Block.add (Block.part data8_33 2043 1894) (Block.part data8_34 0 2524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_33 2043 1894 (by decide +kernel)) (Block.ok.part holds8_34 0 2524 (by decide +kernel)))

theorem holds7_31 : Block.ok 16 data7_31 :=
  Block.pass (b := (Block.add (Block.part data8_32 1659 2278) (Block.part data8_33 0 2043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_32 1659 2278 (by decide +kernel)) (Block.ok.part holds8_33 0 2043 (by decide +kernel)))

theorem holds7_30 : Block.ok 16 data7_30 :=
  Block.pass (b := (Block.add (Block.part data8_31 1250 2687) (Block.part data8_32 0 1659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_31 1250 2687 (by decide +kernel)) (Block.ok.part holds8_32 0 1659 (by decide +kernel)))

theorem holds7_29 : Block.ok 16 data7_29 :=
  Block.pass (b := (Block.add (Block.part data8_30 853 3084) (Block.part data8_31 0 1250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_30 853 3084 (by decide +kernel)) (Block.ok.part holds8_31 0 1250 (by decide +kernel)))

theorem holds7_28 : Block.ok 16 data7_28 :=
  Block.pass (b := (Block.add (Block.part data8_29 619 3318) (Block.part data8_30 0 853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_29 619 3318 (by decide +kernel)) (Block.ok.part holds8_30 0 853 (by decide +kernel)))

theorem holds7_27 : Block.ok 16 data7_27 :=
  Block.pass (b := (Block.add (Block.part data8_28 371 3566) (Block.part data8_29 0 619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_28 371 3566 (by decide +kernel)) (Block.ok.part holds8_29 0 619 (by decide +kernel)))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.add (Block.part data8_27 102 3835) (Block.part data8_28 0 371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_27 102 3835 (by decide +kernel)) (Block.ok.part holds8_28 0 371 (by decide +kernel)))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_25 3856 81) (Block.add data8_26 (Block.part data8_27 0 102)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_25 3856 81 (by decide +kernel)) (Block.ok.add holds8_26 (Block.ok.part holds8_27 0 102 (by decide +kernel))))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_24 3679 258) (Block.part data8_25 0 3856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_24 3679 258 (by decide +kernel)) (Block.ok.part holds8_25 0 3856 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_23 3447 490) (Block.part data8_24 0 3679))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 3447 490 (by decide +kernel)) (Block.ok.part holds8_24 0 3679 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_22 3349 588) (Block.part data8_23 0 3447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 3349 588 (by decide +kernel)) (Block.ok.part holds8_23 0 3447 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_21 3257 680) (Block.part data8_22 0 3349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 3257 680 (by decide +kernel)) (Block.ok.part holds8_22 0 3349 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_20 3184 753) (Block.part data8_21 0 3257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 3184 753 (by decide +kernel)) (Block.ok.part holds8_21 0 3257 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_19 3031 906) (Block.part data8_20 0 3184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 3031 906 (by decide +kernel)) (Block.ok.part holds8_20 0 3184 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_18 2833 1104) (Block.part data8_19 0 3031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 2833 1104 (by decide +kernel)) (Block.ok.part holds8_19 0 3031 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_17 2660 1277) (Block.part data8_18 0 2833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 2660 1277 (by decide +kernel)) (Block.ok.part holds8_18 0 2833 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_16 2487 1450) (Block.part data8_17 0 2660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 2487 1450 (by decide +kernel)) (Block.ok.part holds8_17 0 2660 (by decide +kernel)))
