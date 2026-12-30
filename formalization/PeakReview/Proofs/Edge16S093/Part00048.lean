module

public import PeakReview.Proofs.Edge16S093.Part00041

/-! Terminal root 16. The kernel checks every transition on 167,421 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S093
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_10 2005 1935) (Block.part data22_11 0 1408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 2005 1935 (by decide +kernel)) (Block.ok.part holds22_11 0 1408 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_9 2557 1382) (Block.part data22_10 0 2005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 2557 1382 (by decide +kernel)) (Block.ok.part holds22_10 0 2005 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_8 3032 907) (Block.part data22_9 0 2557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 3032 907 (by decide +kernel)) (Block.ok.part holds22_9 0 2557 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_7 3525 414) (Block.part data22_8 0 3032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 3525 414 (by decide +kernel)) (Block.ok.part holds22_8 0 3032 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.part data22_7 271 3254)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 271 3254 (by decide +kernel))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_6 965 2975) (Block.part data22_7 0 271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 965 2975 (by decide +kernel)) (Block.ok.part holds22_7 0 271 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_5 1965 1974) (Block.part data22_6 0 965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1965 1974 (by decide +kernel)) (Block.ok.part holds22_6 0 965 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_4 2899 1040) (Block.part data22_5 0 1965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2899 1040 (by decide +kernel)) (Block.ok.part holds22_5 0 1965 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_3 3918 22) (Block.part data22_4 0 2899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3918 22 (by decide +kernel)) (Block.ok.part holds22_4 0 2899 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.part data22_3 1076 2842)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 1076 2842 (by decide +kernel))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 2340 1599) (Block.part data22_3 0 1076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2340 1599 (by decide +kernel)) (Block.ok.part holds22_3 0 1076 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 3628 311) (Block.part data22_2 0 2340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3628 311 (by decide +kernel)) (Block.ok.part holds22_2 0 2340 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 1040 2588)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 1040 2588 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2328 1611) (Block.part data22_1 0 1040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2328 1611 (by decide +kernel)) (Block.ok.part holds22_1 0 1040 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2328)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2328 (by decide +kernel))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_35 3835 99) data21_36)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 3835 99 (by decide +kernel)) holds21_36)

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_34 3443 491) (Block.part data21_35 0 3835))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 3443 491 (by decide +kernel)) (Block.ok.part holds21_35 0 3835 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_33 2980 954) (Block.part data21_34 0 3443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 2980 954 (by decide +kernel)) (Block.ok.part holds21_34 0 3443 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_32 2407 1528) (Block.part data21_33 0 2980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 2407 1528 (by decide +kernel)) (Block.ok.part holds21_33 0 2980 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_31 1888 2046) (Block.part data21_32 0 2407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 1888 2046 (by decide +kernel)) (Block.ok.part holds21_32 0 2407 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_30 1443 2491) (Block.part data21_31 0 1888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 1443 2491 (by decide +kernel)) (Block.ok.part holds21_31 0 1888 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_29 1184 2750) (Block.part data21_30 0 1443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 1184 2750 (by decide +kernel)) (Block.ok.part holds21_30 0 1443 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_28 962 2973) (Block.part data21_29 0 1184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 962 2973 (by decide +kernel)) (Block.ok.part holds21_29 0 1184 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_27 678 3256) (Block.part data21_28 0 962))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 678 3256 (by decide +kernel)) (Block.ok.part holds21_28 0 962 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_26 347 3587) (Block.part data21_27 0 678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 347 3587 (by decide +kernel)) (Block.ok.part holds21_27 0 678 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_25 125 3809) (Block.part data21_26 0 347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 125 3809 (by decide +kernel)) (Block.ok.part holds21_26 0 347 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_24 149 3786) (Block.part data21_25 0 125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 149 3786 (by decide +kernel)) (Block.ok.part holds21_25 0 125 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_23 294 3640) (Block.part data21_24 0 149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 294 3640 (by decide +kernel)) (Block.ok.part holds21_24 0 149 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_22 396 3538) (Block.part data21_23 0 294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 396 3538 (by decide +kernel)) (Block.ok.part holds21_23 0 294 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_21 454 3480) (Block.part data21_22 0 396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 454 3480 (by decide +kernel)) (Block.ok.part holds21_22 0 396 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_20 529 3406) (Block.part data21_21 0 454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 529 3406 (by decide +kernel)) (Block.ok.part holds21_21 0 454 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_19 747 3187) (Block.part data21_20 0 529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 747 3187 (by decide +kernel)) (Block.ok.part holds21_20 0 529 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_18 1029 2905) (Block.part data21_19 0 747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 1029 2905 (by decide +kernel)) (Block.ok.part holds21_19 0 747 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_17 1186 2748) (Block.part data21_18 0 1029))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 1186 2748 (by decide +kernel)) (Block.ok.part holds21_18 0 1029 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_16 1371 2564) (Block.part data21_17 0 1186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 1371 2564 (by decide +kernel)) (Block.ok.part holds21_17 0 1186 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_15 1665 2269) (Block.part data21_16 0 1371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 1665 2269 (by decide +kernel)) (Block.ok.part holds21_16 0 1371 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_14 2117 1817) (Block.part data21_15 0 1665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 2117 1817 (by decide +kernel)) (Block.ok.part holds21_15 0 1665 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_13 2390 1544) (Block.part data21_14 0 2117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2390 1544 (by decide +kernel)) (Block.ok.part holds21_14 0 2117 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_12 2543 1392) (Block.part data21_13 0 2390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 2543 1392 (by decide +kernel)) (Block.ok.part holds21_13 0 2390 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_11 2762 1172) (Block.part data21_12 0 2543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2762 1172 (by decide +kernel)) (Block.ok.part holds21_12 0 2543 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_10 2999 935) (Block.part data21_11 0 2762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2999 935 (by decide +kernel)) (Block.ok.part holds21_11 0 2762 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_9 3312 622) (Block.part data21_10 0 2999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3312 622 (by decide +kernel)) (Block.ok.part holds21_10 0 2999 (by decide +kernel)))
