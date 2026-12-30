module

public import PeakReview.Proofs.Edge20S016.Part00041

/-! Terminal root 20. The kernel checks every transition on 167,597 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_22 : Block.ok 20 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_25 74 3945) (Block.part data17_26 0 732))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 74 3945 (by decide +kernel)) (Block.ok.part holds17_26 0 732 (by decide +kernel)))

theorem holds16_21 : Block.ok 20 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_23 3449 570) (Block.add data17_24 (Block.part data17_25 0 74)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 3449 570 (by decide +kernel)) (Block.ok.add holds17_24 (Block.ok.part holds17_25 0 74 (by decide +kernel))))

theorem holds16_20 : Block.ok 20 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_22 2815 1205) (Block.part data17_23 0 3449))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 2815 1205 (by decide +kernel)) (Block.ok.part holds17_23 0 3449 (by decide +kernel)))

theorem holds16_19 : Block.ok 20 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_21 2305 1714) (Block.part data17_22 0 2815))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 2305 1714 (by decide +kernel)) (Block.ok.part holds17_22 0 2815 (by decide +kernel)))

theorem holds16_18 : Block.ok 20 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_20 1695 2325) (Block.part data17_21 0 2305))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 1695 2325 (by decide +kernel)) (Block.ok.part holds17_21 0 2305 (by decide +kernel)))

theorem holds16_17 : Block.ok 20 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_19 1091 2928) (Block.part data17_20 0 1695))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 1091 2928 (by decide +kernel)) (Block.ok.part holds17_20 0 1695 (by decide +kernel)))

theorem holds16_16 : Block.ok 20 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_18 422 3597) (Block.part data17_19 0 1091))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 422 3597 (by decide +kernel)) (Block.ok.part holds17_19 0 1091 (by decide +kernel)))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_16 3879 140) (Block.add data17_17 (Block.part data17_18 0 422)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 3879 140 (by decide +kernel)) (Block.ok.add holds17_17 (Block.ok.part holds17_18 0 422 (by decide +kernel))))

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_15 3247 773) (Block.part data17_16 0 3879))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 3247 773 (by decide +kernel)) (Block.ok.part holds17_16 0 3879 (by decide +kernel)))

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_14 2439 1580) (Block.part data17_15 0 3247))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 2439 1580 (by decide +kernel)) (Block.ok.part holds17_15 0 3247 (by decide +kernel)))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_13 1690 2330) (Block.part data17_14 0 2439))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 1690 2330 (by decide +kernel)) (Block.ok.part holds17_14 0 2439 (by decide +kernel)))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_12 1070 2949) (Block.part data17_13 0 1690))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 1070 2949 (by decide +kernel)) (Block.ok.part holds17_13 0 1690 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_11 491 3529) (Block.part data17_12 0 1070))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 491 3529 (by decide +kernel)) (Block.ok.part holds17_12 0 1070 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_9 3822 197) (Block.add data17_10 (Block.part data17_11 0 491)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 3822 197 (by decide +kernel)) (Block.ok.add holds17_10 (Block.ok.part holds17_11 0 491 (by decide +kernel))))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_8 3247 773) (Block.part data17_9 0 3822))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 3247 773 (by decide +kernel)) (Block.ok.part holds17_9 0 3822 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 2645 1374) (Block.part data17_8 0 3247))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 2645 1374 (by decide +kernel)) (Block.ok.part holds17_8 0 3247 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 2207 1813) (Block.part data17_7 0 2645))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2207 1813 (by decide +kernel)) (Block.ok.part holds17_7 0 2645 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 1751 2268) (Block.part data17_6 0 2207))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 1751 2268 (by decide +kernel)) (Block.ok.part holds17_6 0 2207 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 1292 2728) (Block.part data17_5 0 1751))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 1292 2728 (by decide +kernel)) (Block.ok.part holds17_5 0 1751 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 958 3061) (Block.part data17_4 0 1292))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 958 3061 (by decide +kernel)) (Block.ok.part holds17_4 0 1292 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 513 3507) (Block.part data17_3 0 958))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 513 3507 (by decide +kernel)) (Block.ok.part holds17_3 0 958 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 215 3804) (Block.part data17_2 0 513))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 215 3804 (by decide +kernel)) (Block.ok.part holds17_2 0 513 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 215))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 215 (by decide +kernel)))

theorem holds15_53 : Block.ok 20 data15_53 :=
  Block.pass (b := (Block.add (Block.part data16_63 3233 752) data16_64)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_63 3233 752 (by decide +kernel)) holds16_64)

theorem holds15_52 : Block.ok 20 data15_52 :=
  Block.pass (b := (Block.add (Block.part data16_62 2586 1398) (Block.part data16_63 0 3233))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_62 2586 1398 (by decide +kernel)) (Block.ok.part holds16_63 0 3233 (by decide +kernel)))

theorem holds15_51 : Block.ok 20 data15_51 :=
  Block.pass (b := (Block.add (Block.part data16_61 1877 2108) (Block.part data16_62 0 2586))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_61 1877 2108 (by decide +kernel)) (Block.ok.part holds16_62 0 2586 (by decide +kernel)))

theorem holds15_50 : Block.ok 20 data15_50 :=
  Block.pass (b := (Block.add (Block.part data16_60 1221 2764) (Block.part data16_61 0 1877))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_60 1221 2764 (by decide +kernel)) (Block.ok.part holds16_61 0 1877 (by decide +kernel)))

theorem holds15_49 : Block.ok 20 data15_49 :=
  Block.pass (b := (Block.add (Block.part data16_59 610 3374) (Block.part data16_60 0 1221))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_59 610 3374 (by decide +kernel)) (Block.ok.part holds16_60 0 1221 (by decide +kernel)))

theorem holds15_48 : Block.ok 20 data15_48 :=
  Block.pass (b := (Block.add (Block.part data16_57 3959 26) (Block.add data16_58 (Block.part data16_59 0 610)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_57 3959 26 (by decide +kernel)) (Block.ok.add holds16_58 (Block.ok.part holds16_59 0 610 (by decide +kernel))))

theorem holds15_47 : Block.ok 20 data15_47 :=
  Block.pass (b := (Block.add (Block.part data16_56 3311 673) (Block.part data16_57 0 3959))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_56 3311 673 (by decide +kernel)) (Block.ok.part holds16_57 0 3959 (by decide +kernel)))

theorem holds15_46 : Block.ok 20 data15_46 :=
  Block.pass (b := (Block.add (Block.part data16_55 2657 1328) (Block.part data16_56 0 3311))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_55 2657 1328 (by decide +kernel)) (Block.ok.part holds16_56 0 3311 (by decide +kernel)))

theorem holds15_45 : Block.ok 20 data15_45 :=
  Block.pass (b := (Block.add (Block.part data16_54 2073 1912) (Block.part data16_55 0 2657))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_54 2073 1912 (by decide +kernel)) (Block.ok.part holds16_55 0 2657 (by decide +kernel)))

theorem holds15_44 : Block.ok 20 data15_44 :=
  Block.pass (b := (Block.add (Block.part data16_53 1521 2463) (Block.part data16_54 0 2073))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_53 1521 2463 (by decide +kernel)) (Block.ok.part holds16_54 0 2073 (by decide +kernel)))

theorem holds15_43 : Block.ok 20 data15_43 :=
  Block.pass (b := (Block.add (Block.part data16_52 1124 2861) (Block.part data16_53 0 1521))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_52 1124 2861 (by decide +kernel)) (Block.ok.part holds16_53 0 1521 (by decide +kernel)))

theorem holds15_42 : Block.ok 20 data15_42 :=
  Block.pass (b := (Block.add (Block.part data16_51 567 3418) (Block.part data16_52 0 1124))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_51 567 3418 (by decide +kernel)) (Block.ok.part holds16_52 0 1124 (by decide +kernel)))

theorem holds15_41 : Block.ok 20 data15_41 :=
  Block.pass (b := (Block.add (Block.part data16_49 3853 132) (Block.add data16_50 (Block.part data16_51 0 567)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_49 3853 132 (by decide +kernel)) (Block.ok.add holds16_50 (Block.ok.part holds16_51 0 567 (by decide +kernel))))

theorem holds15_40 : Block.ok 20 data15_40 :=
  Block.pass (b := (Block.add (Block.part data16_48 3248 737) (Block.part data16_49 0 3853))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_48 3248 737 (by decide +kernel)) (Block.ok.part holds16_49 0 3853 (by decide +kernel)))

theorem holds15_39 : Block.ok 20 data15_39 :=
  Block.pass (b := (Block.add (Block.part data16_47 2355 1629) (Block.part data16_48 0 3248))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_47 2355 1629 (by decide +kernel)) (Block.ok.part holds16_48 0 3248 (by decide +kernel)))

theorem holds15_38 : Block.ok 20 data15_38 :=
  Block.pass (b := (Block.add (Block.part data16_46 1449 2536) (Block.part data16_47 0 2355))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_46 1449 2536 (by decide +kernel)) (Block.ok.part holds16_47 0 2355 (by decide +kernel)))

theorem holds15_37 : Block.ok 20 data15_37 :=
  Block.pass (b := (Block.add (Block.part data16_45 592 3393) (Block.part data16_46 0 1449))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_45 592 3393 (by decide +kernel)) (Block.ok.part holds16_46 0 1449 (by decide +kernel)))

theorem holds15_36 : Block.ok 20 data15_36 :=
  Block.pass (b := (Block.add (Block.part data16_43 3707 278) (Block.add data16_44 (Block.part data16_45 0 592)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_43 3707 278 (by decide +kernel)) (Block.ok.add holds16_44 (Block.ok.part holds16_45 0 592 (by decide +kernel))))

theorem holds15_35 : Block.ok 20 data15_35 :=
  Block.pass (b := (Block.add (Block.part data16_42 2902 1083) (Block.part data16_43 0 3707))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_42 2902 1083 (by decide +kernel)) (Block.ok.part holds16_43 0 3707 (by decide +kernel)))
