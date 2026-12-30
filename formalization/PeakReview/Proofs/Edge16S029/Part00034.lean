module

public import PeakReview.Proofs.Edge16S029.Part00027

/-! Terminal root 16. The kernel checks every transition on 167,111 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_58 : Block.ok 16 data21_58 :=
  Block.pass (b := (Block.add (Block.part data22_50 2018 2004) (Block.part data22_51 0 933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_50 2018 2004 (by decide +kernel)) (Block.ok.part holds22_51 0 933 (by decide +kernel)))

theorem holds21_57 : Block.ok 16 data21_57 :=
  Block.pass (b := (Block.add (Block.part data22_49 2983 1038) (Block.part data22_50 0 2018))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_49 2983 1038 (by decide +kernel)) (Block.ok.part holds22_50 0 2018 (by decide +kernel)))

theorem holds21_56 : Block.ok 16 data21_56 :=
  Block.pass (b := (Block.add (Block.part data22_48 3767 255) (Block.part data22_49 0 2983))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_48 3767 255 (by decide +kernel)) (Block.ok.part holds22_49 0 2983 (by decide +kernel)))

theorem holds21_55 : Block.ok 16 data21_55 :=
  Block.pass (b := (Block.part data22_48 528 3239)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_48 528 3239 (by decide +kernel))

theorem holds21_54 : Block.ok 16 data21_54 :=
  Block.pass (b := (Block.add (Block.part data22_47 1351 2671) (Block.part data22_48 0 528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_47 1351 2671 (by decide +kernel)) (Block.ok.part holds22_48 0 528 (by decide +kernel)))

theorem holds21_53 : Block.ok 16 data21_53 :=
  Block.pass (b := (Block.add (Block.part data22_46 2035 1986) (Block.part data22_47 0 1351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_46 2035 1986 (by decide +kernel)) (Block.ok.part holds22_47 0 1351 (by decide +kernel)))

theorem holds21_52 : Block.ok 16 data21_52 :=
  Block.pass (b := (Block.add (Block.part data22_45 2858 1164) (Block.part data22_46 0 2035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_45 2858 1164 (by decide +kernel)) (Block.ok.part holds22_46 0 2035 (by decide +kernel)))

theorem holds21_51 : Block.ok 16 data21_51 :=
  Block.pass (b := (Block.add (Block.part data22_44 3644 377) (Block.part data22_45 0 2858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_44 3644 377 (by decide +kernel)) (Block.ok.part holds22_45 0 2858 (by decide +kernel)))

theorem holds21_50 : Block.ok 16 data21_50 :=
  Block.pass (b := (Block.part data22_44 160 3484)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_44 160 3484 (by decide +kernel))

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.add (Block.part data22_43 673 3349) (Block.part data22_44 0 160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_43 673 3349 (by decide +kernel)) (Block.ok.part holds22_44 0 160 (by decide +kernel)))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.add (Block.part data22_42 1149 2873) (Block.part data22_43 0 673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_42 1149 2873 (by decide +kernel)) (Block.ok.part holds22_43 0 673 (by decide +kernel)))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part data22_41 1642 2379) (Block.part data22_42 0 1149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_41 1642 2379 (by decide +kernel)) (Block.ok.part holds22_42 0 1149 (by decide +kernel)))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_40 2079 1943) (Block.part data22_41 0 1642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_40 2079 1943 (by decide +kernel)) (Block.ok.part holds22_41 0 1642 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part data22_39 2523 1498) (Block.part data22_40 0 2079))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_39 2523 1498 (by decide +kernel)) (Block.ok.part holds22_40 0 2079 (by decide +kernel)))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part data22_38 2991 1031) (Block.part data22_39 0 2523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 2991 1031 (by decide +kernel)) (Block.ok.part holds22_39 0 2523 (by decide +kernel)))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part data22_37 3251 771) (Block.part data22_38 0 2991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 3251 771 (by decide +kernel)) (Block.ok.part holds22_38 0 2991 (by decide +kernel)))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_36 3385 636) (Block.part data22_37 0 3251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 3385 636 (by decide +kernel)) (Block.ok.part holds22_37 0 3251 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_35 3484 538) (Block.part data22_36 0 3385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 3484 538 (by decide +kernel)) (Block.ok.part holds22_36 0 3385 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_34 3782 239) (Block.part data22_35 0 3484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 3782 239 (by decide +kernel)) (Block.ok.part holds22_35 0 3484 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.part data22_34 58 3724)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_34 58 3724 (by decide +kernel))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_33 421 3601) (Block.part data22_34 0 58))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 421 3601 (by decide +kernel)) (Block.ok.part holds22_34 0 58 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_32 730 3292) (Block.part data22_33 0 421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 730 3292 (by decide +kernel)) (Block.ok.part holds22_33 0 421 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_31 1077 2944) (Block.part data22_32 0 730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 1077 2944 (by decide +kernel)) (Block.ok.part holds22_32 0 730 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_30 1359 2663) (Block.part data22_31 0 1077))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 1359 2663 (by decide +kernel)) (Block.ok.part holds22_31 0 1077 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_29 1574 2447) (Block.part data22_30 0 1359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 1574 2447 (by decide +kernel)) (Block.ok.part holds22_30 0 1359 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_28 1674 2348) (Block.part data22_29 0 1574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 1674 2348 (by decide +kernel)) (Block.ok.part holds22_29 0 1574 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_27 2036 1985) (Block.part data22_28 0 1674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 2036 1985 (by decide +kernel)) (Block.ok.part holds22_28 0 1674 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_26 2400 1622) (Block.part data22_27 0 2036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 2400 1622 (by decide +kernel)) (Block.ok.part holds22_27 0 2036 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_25 2713 1309) (Block.part data22_26 0 2400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 2713 1309 (by decide +kernel)) (Block.ok.part holds22_26 0 2400 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_24 2911 1110) (Block.part data22_25 0 2713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 2911 1110 (by decide +kernel)) (Block.ok.part holds22_25 0 2713 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_23 3206 816) (Block.part data22_24 0 2911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 3206 816 (by decide +kernel)) (Block.ok.part holds22_24 0 2911 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_22 3455 566) (Block.part data22_23 0 3206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 3455 566 (by decide +kernel)) (Block.ok.part holds22_23 0 3206 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_21 3771 251) (Block.part data22_22 0 3455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 3771 251 (by decide +kernel)) (Block.ok.part holds22_22 0 3455 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_20 4015 7) (Block.part data22_21 0 3771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 4015 7 (by decide +kernel)) (Block.ok.part holds22_21 0 3771 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.part data22_20 327 3688)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_20 327 3688 (by decide +kernel))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_19 893 3128) (Block.part data22_20 0 327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 893 3128 (by decide +kernel)) (Block.ok.part holds22_20 0 327 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_18 1546 2476) (Block.part data22_19 0 893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 1546 2476 (by decide +kernel)) (Block.ok.part holds22_19 0 893 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_17 1898 2123) (Block.part data22_18 0 1546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 1898 2123 (by decide +kernel)) (Block.ok.part holds22_18 0 1546 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_16 2198 1824) (Block.part data22_17 0 1898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 2198 1824 (by decide +kernel)) (Block.ok.part holds22_17 0 1898 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_15 2496 1526) (Block.part data22_16 0 2198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 2496 1526 (by decide +kernel)) (Block.ok.part holds22_16 0 2198 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_14 2740 1281) (Block.part data22_15 0 2496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 2740 1281 (by decide +kernel)) (Block.ok.part holds22_15 0 2496 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_13 3242 780) (Block.part data22_14 0 2740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 3242 780 (by decide +kernel)) (Block.ok.part holds22_14 0 2740 (by decide +kernel)))
