module

public import PeakReview.Proofs.Edge16S101.Part00058

/-! Terminal root 16. The kernel checks every transition on 168,637 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_54 : Block.ok 16 data16_54 :=
  Block.pass (b := (Block.add (Block.part data17_78 314 3693) (Block.part data17_79 0 1929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_78 314 3693 (by decide +kernel)) (Block.ok.part holds17_79 0 1929 (by decide +kernel)))

theorem holds16_53 : Block.ok 16 data16_53 :=
  Block.pass (b := (Block.add (Block.part data17_76 2576 1431) (Block.add data17_77 (Block.part data17_78 0 314)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_76 2576 1431 (by decide +kernel)) (Block.ok.add holds17_77 (Block.ok.part holds17_78 0 314 (by decide +kernel))))

theorem holds16_52 : Block.ok 16 data16_52 :=
  Block.pass (b := (Block.add (Block.part data17_75 858 3149) (Block.part data17_76 0 2576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_75 858 3149 (by decide +kernel)) (Block.ok.part holds17_76 0 2576 (by decide +kernel)))

theorem holds16_51 : Block.ok 16 data16_51 :=
  Block.pass (b := (Block.add (Block.part data17_73 2982 1025) (Block.add data17_74 (Block.part data17_75 0 858)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_73 2982 1025 (by decide +kernel)) (Block.ok.add holds17_74 (Block.ok.part holds17_75 0 858 (by decide +kernel))))

theorem holds16_50 : Block.ok 16 data16_50 :=
  Block.pass (b := (Block.add (Block.part data17_72 1156 2851) (Block.part data17_73 0 2982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_72 1156 2851 (by decide +kernel)) (Block.ok.part holds17_73 0 2982 (by decide +kernel)))

theorem holds16_49 : Block.ok 16 data16_49 :=
  Block.pass (b := (Block.add (Block.part data17_70 3377 630) (Block.add data17_71 (Block.part data17_72 0 1156)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_70 3377 630 (by decide +kernel)) (Block.ok.add holds17_71 (Block.ok.part holds17_72 0 1156 (by decide +kernel))))

theorem holds16_48 : Block.ok 16 data16_48 :=
  Block.pass (b := (Block.add (Block.part data17_69 1418 2590) (Block.part data17_70 0 3377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_69 1418 2590 (by decide +kernel)) (Block.ok.part holds17_70 0 3377 (by decide +kernel)))

theorem holds16_47 : Block.ok 16 data16_47 :=
  Block.pass (b := (Block.add (Block.part data17_67 3536 471) (Block.add data17_68 (Block.part data17_69 0 1418)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_67 3536 471 (by decide +kernel)) (Block.ok.add holds17_68 (Block.ok.part holds17_69 0 1418 (by decide +kernel))))

theorem holds16_46 : Block.ok 16 data16_46 :=
  Block.pass (b := (Block.add (Block.part data17_66 1551 2456) (Block.part data17_67 0 3536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_66 1551 2456 (by decide +kernel)) (Block.ok.part holds17_67 0 3536 (by decide +kernel)))

theorem holds16_45 : Block.ok 16 data16_45 :=
  Block.pass (b := (Block.add (Block.part data17_64 3626 381) (Block.add data17_65 (Block.part data17_66 0 1551)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_64 3626 381 (by decide +kernel)) (Block.ok.add holds17_65 (Block.ok.part holds17_66 0 1551 (by decide +kernel))))

theorem holds16_44 : Block.ok 16 data16_44 :=
  Block.pass (b := (Block.add (Block.part data17_63 1695 2313) (Block.part data17_64 0 3626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_63 1695 2313 (by decide +kernel)) (Block.ok.part holds17_64 0 3626 (by decide +kernel)))

theorem holds16_43 : Block.ok 16 data16_43 :=
  Block.pass (b := (Block.add (Block.part data17_61 3847 160) (Block.add data17_62 (Block.part data17_63 0 1695)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_61 3847 160 (by decide +kernel)) (Block.ok.add holds17_62 (Block.ok.part holds17_63 0 1695 (by decide +kernel))))

theorem holds16_42 : Block.ok 16 data16_42 :=
  Block.pass (b := (Block.add (Block.part data17_60 1947 2060) (Block.part data17_61 0 3847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_60 1947 2060 (by decide +kernel)) (Block.ok.part holds17_61 0 3847 (by decide +kernel)))

theorem holds16_41 : Block.ok 16 data16_41 :=
  Block.pass (b := (Block.add (Block.part data17_59 83 3924) (Block.part data17_60 0 1947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_59 83 3924 (by decide +kernel)) (Block.ok.part holds17_60 0 1947 (by decide +kernel)))

theorem holds16_40 : Block.ok 16 data16_40 :=
  Block.pass (b := (Block.add (Block.part data17_57 2215 1792) (Block.add data17_58 (Block.part data17_59 0 83)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_57 2215 1792 (by decide +kernel)) (Block.ok.add holds17_58 (Block.ok.part holds17_59 0 83 (by decide +kernel))))

theorem holds16_39 : Block.ok 16 data16_39 :=
  Block.pass (b := (Block.add (Block.part data17_56 288 3719) (Block.part data17_57 0 2215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_56 288 3719 (by decide +kernel)) (Block.ok.part holds17_57 0 2215 (by decide +kernel)))

theorem holds16_38 : Block.ok 16 data16_38 :=
  Block.pass (b := (Block.add (Block.part data17_54 2373 1634) (Block.add data17_55 (Block.part data17_56 0 288)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_54 2373 1634 (by decide +kernel)) (Block.ok.add holds17_55 (Block.ok.part holds17_56 0 288 (by decide +kernel))))

theorem holds16_37 : Block.ok 16 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_53 557 3451) (Block.part data17_54 0 2373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_53 557 3451 (by decide +kernel)) (Block.ok.part holds17_54 0 2373 (by decide +kernel)))

theorem holds16_36 : Block.ok 16 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_51 2621 1386) (Block.add data17_52 (Block.part data17_53 0 557)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_51 2621 1386 (by decide +kernel)) (Block.ok.add holds17_52 (Block.ok.part holds17_53 0 557 (by decide +kernel))))

theorem holds16_35 : Block.ok 16 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_50 781 3226) (Block.part data17_51 0 2621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_50 781 3226 (by decide +kernel)) (Block.ok.part holds17_51 0 2621 (by decide +kernel)))

theorem holds16_34 : Block.ok 16 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_48 2950 1057) (Block.add data17_49 (Block.part data17_50 0 781)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_48 2950 1057 (by decide +kernel)) (Block.ok.add holds17_49 (Block.ok.part holds17_50 0 781 (by decide +kernel))))

theorem holds16_33 : Block.ok 16 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_47 938 3070) (Block.part data17_48 0 2950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_47 938 3070 (by decide +kernel)) (Block.ok.part holds17_48 0 2950 (by decide +kernel)))

theorem holds16_32 : Block.ok 16 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_45 3107 900) (Block.add data17_46 (Block.part data17_47 0 938)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_45 3107 900 (by decide +kernel)) (Block.ok.add holds17_46 (Block.ok.part holds17_47 0 938 (by decide +kernel))))

theorem holds16_31 : Block.ok 16 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_44 1294 2713) (Block.part data17_45 0 3107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_44 1294 2713 (by decide +kernel)) (Block.ok.part holds17_45 0 3107 (by decide +kernel)))

theorem holds16_30 : Block.ok 16 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_42 3381 627) (Block.add data17_43 (Block.part data17_44 0 1294)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_42 3381 627 (by decide +kernel)) (Block.ok.add holds17_43 (Block.ok.part holds17_44 0 1294 (by decide +kernel))))

theorem holds16_29 : Block.ok 16 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_41 1539 2468) (Block.part data17_42 0 3381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_41 1539 2468 (by decide +kernel)) (Block.ok.part holds17_42 0 3381 (by decide +kernel)))

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_39 3728 279) (Block.add data17_40 (Block.part data17_41 0 1539)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 3728 279 (by decide +kernel)) (Block.ok.add holds17_40 (Block.ok.part holds17_41 0 1539 (by decide +kernel))))

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_38 1801 2206) (Block.part data17_39 0 3728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 1801 2206 (by decide +kernel)) (Block.ok.part holds17_39 0 3728 (by decide +kernel)))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_36 3909 98) (Block.add data17_37 (Block.part data17_38 0 1801)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 3909 98 (by decide +kernel)) (Block.ok.add holds17_37 (Block.ok.part holds17_38 0 1801 (by decide +kernel))))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_35 2019 1988) (Block.part data17_36 0 3909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 2019 1988 (by decide +kernel)) (Block.ok.part holds17_36 0 3909 (by decide +kernel)))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_34 324 3683) (Block.part data17_35 0 2019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 324 3683 (by decide +kernel)) (Block.ok.part holds17_35 0 2019 (by decide +kernel)))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_32 2384 1623) (Block.add data17_33 (Block.part data17_34 0 324)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 2384 1623 (by decide +kernel)) (Block.ok.add holds17_33 (Block.ok.part holds17_34 0 324 (by decide +kernel))))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_31 358 3650) (Block.part data17_32 0 2384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 358 3650 (by decide +kernel)) (Block.ok.part holds17_32 0 2384 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_29 2461 1546) (Block.add data17_30 (Block.part data17_31 0 358)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 2461 1546 (by decide +kernel)) (Block.ok.add holds17_30 (Block.ok.part holds17_31 0 358 (by decide +kernel))))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_28 645 3362) (Block.part data17_29 0 2461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 645 3362 (by decide +kernel)) (Block.ok.part holds17_29 0 2461 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_26 2927 1081) (Block.add data17_27 (Block.part data17_28 0 645)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 2927 1081 (by decide +kernel)) (Block.ok.add holds17_27 (Block.ok.part holds17_28 0 645 (by decide +kernel))))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_25 1156 2851) (Block.part data17_26 0 2927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 1156 2851 (by decide +kernel)) (Block.ok.part holds17_26 0 2927 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_23 3312 695) (Block.add data17_24 (Block.part data17_25 0 1156)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 3312 695 (by decide +kernel)) (Block.ok.add holds17_24 (Block.ok.part holds17_25 0 1156 (by decide +kernel))))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_22 1475 2532) (Block.part data17_23 0 3312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 1475 2532 (by decide +kernel)) (Block.ok.part holds17_23 0 3312 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_20 3754 253) (Block.add data17_21 (Block.part data17_22 0 1475)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 3754 253 (by decide +kernel)) (Block.ok.add holds17_21 (Block.ok.part holds17_22 0 1475 (by decide +kernel))))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_19 2031 1976) (Block.part data17_20 0 3754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 2031 1976 (by decide +kernel)) (Block.ok.part holds17_20 0 3754 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_18 420 3587) (Block.part data17_19 0 2031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 420 3587 (by decide +kernel)) (Block.ok.part holds17_19 0 2031 (by decide +kernel)))
