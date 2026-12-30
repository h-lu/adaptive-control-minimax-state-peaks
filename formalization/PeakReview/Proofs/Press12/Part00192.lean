module

public import PeakReview.Proofs.Press12.Part00186

/-! Terminal root 12. The kernel checks every transition on 146,506 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds32_28 : Block.ok 12 data32_28 :=
  Block.pass (b := (Block.add (Block.part data33_32 624 3463) (Block.part data33_33 0 1083))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_32 624 3463 (by decide +kernel)) (Block.ok.part holds33_33 0 1083 (by decide +kernel)))

theorem holds32_27 : Block.ok 12 data32_27 :=
  Block.pass (b := (Block.add (Block.part data33_31 112 3975) (Block.part data33_32 0 624))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_31 112 3975 (by decide +kernel)) (Block.ok.part holds33_32 0 624 (by decide +kernel)))

theorem holds32_26 : Block.ok 12 data32_26 :=
  Block.pass (b := (Block.add (Block.part data33_29 3541 546) (Block.add data33_30 (Block.part data33_31 0 112)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_29 3541 546 (by decide +kernel)) (Block.ok.add holds33_30 (Block.ok.part holds33_31 0 112 (by decide +kernel))))

theorem holds32_25 : Block.ok 12 data32_25 :=
  Block.pass (b := (Block.add (Block.part data33_28 2878 1209) (Block.part data33_29 0 3541))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_28 2878 1209 (by decide +kernel)) (Block.ok.part holds33_29 0 3541 (by decide +kernel)))

theorem holds32_24 : Block.ok 12 data32_24 :=
  Block.pass (b := (Block.add (Block.part data33_27 2332 1755) (Block.part data33_28 0 2878))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_27 2332 1755 (by decide +kernel)) (Block.ok.part holds33_28 0 2878 (by decide +kernel)))

theorem holds32_23 : Block.ok 12 data32_23 :=
  Block.pass (b := (Block.add (Block.part data33_26 1720 2367) (Block.part data33_27 0 2332))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_26 1720 2367 (by decide +kernel)) (Block.ok.part holds33_27 0 2332 (by decide +kernel)))

theorem holds32_22 : Block.ok 12 data32_22 :=
  Block.pass (b := (Block.add (Block.part data33_25 1140 2947) (Block.part data33_26 0 1720))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_25 1140 2947 (by decide +kernel)) (Block.ok.part holds33_26 0 1720 (by decide +kernel)))

theorem holds32_21 : Block.ok 12 data32_21 :=
  Block.pass (b := (Block.add (Block.part data33_24 566 3521) (Block.part data33_25 0 1140))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_24 566 3521 (by decide +kernel)) (Block.ok.part holds33_25 0 1140 (by decide +kernel)))

theorem holds32_20 : Block.ok 12 data32_20 :=
  Block.pass (b := (Block.add (Block.part data33_22 4078 9) (Block.add data33_23 (Block.part data33_24 0 566)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_22 4078 9 (by decide +kernel)) (Block.ok.add holds33_23 (Block.ok.part holds33_24 0 566 (by decide +kernel))))

theorem holds32_19 : Block.ok 12 data32_19 :=
  Block.pass (b := (Block.add (Block.part data33_21 3484 603) (Block.part data33_22 0 4078))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_21 3484 603 (by decide +kernel)) (Block.ok.part holds33_22 0 4078 (by decide +kernel)))

theorem holds32_18 : Block.ok 12 data32_18 :=
  Block.pass (b := (Block.add (Block.part data33_20 2930 1157) (Block.part data33_21 0 3484))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_20 2930 1157 (by decide +kernel)) (Block.ok.part holds33_21 0 3484 (by decide +kernel)))

theorem holds32_17 : Block.ok 12 data32_17 :=
  Block.pass (b := (Block.add (Block.part data33_19 2400 1687) (Block.part data33_20 0 2930))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_19 2400 1687 (by decide +kernel)) (Block.ok.part holds33_20 0 2930 (by decide +kernel)))

theorem holds32_16 : Block.ok 12 data32_16 :=
  Block.pass (b := (Block.add (Block.part data33_18 1922 2165) (Block.part data33_19 0 2400))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_18 1922 2165 (by decide +kernel)) (Block.ok.part holds33_19 0 2400 (by decide +kernel)))

theorem holds32_15 : Block.ok 12 data32_15 :=
  Block.pass (b := (Block.add (Block.part data33_17 1321 2766) (Block.part data33_18 0 1922))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_17 1321 2766 (by decide +kernel)) (Block.ok.part holds33_18 0 1922 (by decide +kernel)))

theorem holds32_14 : Block.ok 12 data32_14 :=
  Block.pass (b := (Block.add (Block.part data33_16 692 3395) (Block.part data33_17 0 1321))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_16 692 3395 (by decide +kernel)) (Block.ok.part holds33_17 0 1321 (by decide +kernel)))

theorem holds32_13 : Block.ok 12 data32_13 :=
  Block.pass (b := (Block.add (Block.part data33_15 239 3848) (Block.part data33_16 0 692))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_15 239 3848 (by decide +kernel)) (Block.ok.part holds33_16 0 692 (by decide +kernel)))

theorem holds32_12 : Block.ok 12 data32_12 :=
  Block.pass (b := (Block.add (Block.part data33_13 3922 165) (Block.add data33_14 (Block.part data33_15 0 239)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_13 3922 165 (by decide +kernel)) (Block.ok.add holds33_14 (Block.ok.part holds33_15 0 239 (by decide +kernel))))

theorem holds32_11 : Block.ok 12 data32_11 :=
  Block.pass (b := (Block.add (Block.part data33_12 3444 643) (Block.part data33_13 0 3922))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_12 3444 643 (by decide +kernel)) (Block.ok.part holds33_13 0 3922 (by decide +kernel)))

theorem holds32_10 : Block.ok 12 data32_10 :=
  Block.pass (b := (Block.add (Block.part data33_11 2988 1099) (Block.part data33_12 0 3444))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_11 2988 1099 (by decide +kernel)) (Block.ok.part holds33_12 0 3444 (by decide +kernel)))

theorem holds32_9 : Block.ok 12 data32_9 :=
  Block.pass (b := (Block.add (Block.part data33_10 2526 1561) (Block.part data33_11 0 2988))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_10 2526 1561 (by decide +kernel)) (Block.ok.part holds33_11 0 2988 (by decide +kernel)))

theorem holds32_8 : Block.ok 12 data32_8 :=
  Block.pass (b := (Block.add (Block.part data33_9 2071 2016) (Block.part data33_10 0 2526))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_9 2071 2016 (by decide +kernel)) (Block.ok.part holds33_10 0 2526 (by decide +kernel)))

theorem holds32_7 : Block.ok 12 data32_7 :=
  Block.pass (b := (Block.add (Block.part data33_8 1395 2692) (Block.part data33_9 0 2071))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_8 1395 2692 (by decide +kernel)) (Block.ok.part holds33_9 0 2071 (by decide +kernel)))

theorem holds32_6 : Block.ok 12 data32_6 :=
  Block.pass (b := (Block.add (Block.part data33_7 725 3362) (Block.part data33_8 0 1395))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_7 725 3362 (by decide +kernel)) (Block.ok.part holds33_8 0 1395 (by decide +kernel)))

theorem holds32_5 : Block.ok 12 data32_5 :=
  Block.pass (b := (Block.add (Block.part data33_5 3944 143) (Block.add data33_6 (Block.part data33_7 0 725)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_5 3944 143 (by decide +kernel)) (Block.ok.add holds33_6 (Block.ok.part holds33_7 0 725 (by decide +kernel))))

theorem holds32_4 : Block.ok 12 data32_4 :=
  Block.pass (b := (Block.add (Block.part data33_4 3093 994) (Block.part data33_5 0 3944))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_4 3093 994 (by decide +kernel)) (Block.ok.part holds33_5 0 3944 (by decide +kernel)))

theorem holds32_3 : Block.ok 12 data32_3 :=
  Block.pass (b := (Block.add (Block.part data33_3 2166 1921) (Block.part data33_4 0 3093))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_3 2166 1921 (by decide +kernel)) (Block.ok.part holds33_4 0 3093 (by decide +kernel)))

theorem holds32_2 : Block.ok 12 data32_2 :=
  Block.pass (b := (Block.add (Block.part data33_2 1293 2794) (Block.part data33_3 0 2166))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_2 1293 2794 (by decide +kernel)) (Block.ok.part holds33_3 0 2166 (by decide +kernel)))

theorem holds32_1 : Block.ok 12 data32_1 :=
  Block.pass (b := (Block.add (Block.part data33_1 639 3448) (Block.part data33_2 0 1293))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_1 639 3448 (by decide +kernel)) (Block.ok.part holds33_2 0 1293 (by decide +kernel)))

theorem holds32_0 : Block.ok 12 data32_0 :=
  Block.pass (b := (Block.add data33_0 (Block.part data33_1 0 639))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add holds33_0 (Block.ok.part holds33_1 0 639 (by decide +kernel)))

theorem holds31_72 : Block.ok 12 data31_72 :=
  Block.pass (b := (Block.add (Block.part data32_84 3597 475) data32_85)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_84 3597 475 (by decide +kernel)) holds32_85)

theorem holds31_71 : Block.ok 12 data31_71 :=
  Block.pass (b := (Block.add (Block.part data32_83 3024 1048) (Block.part data32_84 0 3597))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_83 3024 1048 (by decide +kernel)) (Block.ok.part holds32_84 0 3597 (by decide +kernel)))

theorem holds31_70 : Block.ok 12 data31_70 :=
  Block.pass (b := (Block.add (Block.part data32_82 2514 1558) (Block.part data32_83 0 3024))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_82 2514 1558 (by decide +kernel)) (Block.ok.part holds32_83 0 3024 (by decide +kernel)))

theorem holds31_69 : Block.ok 12 data31_69 :=
  Block.pass (b := (Block.add (Block.part data32_81 1938 2134) (Block.part data32_82 0 2514))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_81 1938 2134 (by decide +kernel)) (Block.ok.part holds32_82 0 2514 (by decide +kernel)))

theorem holds31_68 : Block.ok 12 data31_68 :=
  Block.pass (b := (Block.add (Block.part data32_80 1289 2783) (Block.part data32_81 0 1938))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_80 1289 2783 (by decide +kernel)) (Block.ok.part holds32_81 0 1938 (by decide +kernel)))

theorem holds31_67 : Block.ok 12 data31_67 :=
  Block.pass (b := (Block.add (Block.part data32_79 486 3586) (Block.part data32_80 0 1289))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_79 486 3586 (by decide +kernel)) (Block.ok.part holds32_80 0 1289 (by decide +kernel)))

theorem holds31_66 : Block.ok 12 data31_66 :=
  Block.pass (b := (Block.add (Block.part data32_77 3928 144) (Block.add data32_78 (Block.part data32_79 0 486)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_77 3928 144 (by decide +kernel)) (Block.ok.add holds32_78 (Block.ok.part holds32_79 0 486 (by decide +kernel))))
