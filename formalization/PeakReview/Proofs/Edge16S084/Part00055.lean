module

public import PeakReview.Proofs.Edge16S084.Part00048

/-! Terminal root 16. The kernel checks every transition on 168,358 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_29 3421 592) (Block.part data20_30 0 3862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 3421 592 (by decide +kernel)) (Block.ok.part holds20_30 0 3862 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_28 3103 910) (Block.part data20_29 0 3421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 3103 910 (by decide +kernel)) (Block.ok.part holds20_29 0 3421 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_27 2742 1271) (Block.part data20_28 0 3103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 2742 1271 (by decide +kernel)) (Block.ok.part holds20_28 0 3103 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_26 2461 1552) (Block.part data20_27 0 2742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 2461 1552 (by decide +kernel)) (Block.ok.part holds20_27 0 2742 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_25 2202 1811) (Block.part data20_26 0 2461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 2202 1811 (by decide +kernel)) (Block.ok.part holds20_26 0 2461 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_24 1920 2093) (Block.part data20_25 0 2202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 1920 2093 (by decide +kernel)) (Block.ok.part holds20_25 0 2202 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_23 1673 2340) (Block.part data20_24 0 1920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 1673 2340 (by decide +kernel)) (Block.ok.part holds20_24 0 1920 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_22 1431 2582) (Block.part data20_23 0 1673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 1431 2582 (by decide +kernel)) (Block.ok.part holds20_23 0 1673 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_21 1138 2875) (Block.part data20_22 0 1431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 1138 2875 (by decide +kernel)) (Block.ok.part holds20_22 0 1431 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_20 972 3040) (Block.part data20_21 0 1138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 972 3040 (by decide +kernel)) (Block.ok.part holds20_21 0 1138 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_19 870 3143) (Block.part data20_20 0 972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 870 3143 (by decide +kernel)) (Block.ok.part holds20_20 0 972 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_18 651 3362) (Block.part data20_19 0 870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 651 3362 (by decide +kernel)) (Block.ok.part holds20_19 0 870 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_17 445 3568) (Block.part data20_18 0 651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 445 3568 (by decide +kernel)) (Block.ok.part holds20_18 0 651 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_16 212 3801) (Block.part data20_17 0 445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 212 3801 (by decide +kernel)) (Block.ok.part holds20_17 0 445 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_15 107 3906) (Block.part data20_16 0 212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 107 3906 (by decide +kernel)) (Block.ok.part holds20_16 0 212 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_13 3932 81) (Block.add data20_14 (Block.part data20_15 0 107)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 3932 81 (by decide +kernel)) (Block.ok.add holds20_14 (Block.ok.part holds20_15 0 107 (by decide +kernel))))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_12 3645 368) (Block.part data20_13 0 3932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 3645 368 (by decide +kernel)) (Block.ok.part holds20_13 0 3932 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_11 3207 806) (Block.part data20_12 0 3645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 3207 806 (by decide +kernel)) (Block.ok.part holds20_12 0 3645 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_10 2754 1258) (Block.part data20_11 0 3207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 2754 1258 (by decide +kernel)) (Block.ok.part holds20_11 0 3207 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_9 2290 1723) (Block.part data20_10 0 2754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 2290 1723 (by decide +kernel)) (Block.ok.part holds20_10 0 2754 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_8 1967 2046) (Block.part data20_9 0 2290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1967 2046 (by decide +kernel)) (Block.ok.part holds20_9 0 2290 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_7 1714 2299) (Block.part data20_8 0 1967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1714 2299 (by decide +kernel)) (Block.ok.part holds20_8 0 1967 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_6 1507 2506) (Block.part data20_7 0 1714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1507 2506 (by decide +kernel)) (Block.ok.part holds20_7 0 1714 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 1218 2795) (Block.part data20_6 0 1507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1218 2795 (by decide +kernel)) (Block.ok.part holds20_6 0 1507 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 900 3113) (Block.part data20_5 0 1218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 900 3113 (by decide +kernel)) (Block.ok.part holds20_5 0 1218 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 573 3440) (Block.part data20_4 0 900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 573 3440 (by decide +kernel)) (Block.ok.part holds20_4 0 900 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 364 3649) (Block.part data20_3 0 573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 364 3649 (by decide +kernel)) (Block.ok.part holds20_3 0 573 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 208 3805) (Block.part data20_2 0 364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 208 3805 (by decide +kernel)) (Block.ok.part holds20_2 0 364 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 208 (by decide +kernel)))

theorem holds18_78 : Block.ok 16 data18_78 :=
  Block.pass (b := (Block.add (Block.part data19_97 3154 857) data19_98)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_97 3154 857 (by decide +kernel)) holds19_98)

theorem holds18_77 : Block.ok 16 data18_77 :=
  Block.pass (b := (Block.add (Block.part data19_96 2122 1889) (Block.part data19_97 0 3154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_96 2122 1889 (by decide +kernel)) (Block.ok.part holds19_97 0 3154 (by decide +kernel)))

theorem holds18_76 : Block.ok 16 data18_76 :=
  Block.pass (b := (Block.add (Block.part data19_95 1025 2986) (Block.part data19_96 0 2122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_95 1025 2986 (by decide +kernel)) (Block.ok.part holds19_96 0 2122 (by decide +kernel)))

theorem holds18_75 : Block.ok 16 data18_75 :=
  Block.pass (b := (Block.add (Block.part data19_93 3798 213) (Block.add data19_94 (Block.part data19_95 0 1025)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_93 3798 213 (by decide +kernel)) (Block.ok.add holds19_94 (Block.ok.part holds19_95 0 1025 (by decide +kernel))))

theorem holds18_74 : Block.ok 16 data18_74 :=
  Block.pass (b := (Block.add (Block.part data19_92 2660 1351) (Block.part data19_93 0 3798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_92 2660 1351 (by decide +kernel)) (Block.ok.part holds19_93 0 3798 (by decide +kernel)))

theorem holds18_73 : Block.ok 16 data18_73 :=
  Block.pass (b := (Block.add (Block.part data19_91 1610 2400) (Block.part data19_92 0 2660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_91 1610 2400 (by decide +kernel)) (Block.ok.part holds19_92 0 2660 (by decide +kernel)))

theorem holds18_72 : Block.ok 16 data18_72 :=
  Block.pass (b := (Block.add (Block.part data19_90 543 3468) (Block.part data19_91 0 1610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_90 543 3468 (by decide +kernel)) (Block.ok.part holds19_91 0 1610 (by decide +kernel)))

theorem holds18_71 : Block.ok 16 data18_71 :=
  Block.pass (b := (Block.add (Block.part data19_88 3536 475) (Block.add data19_89 (Block.part data19_90 0 543)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_88 3536 475 (by decide +kernel)) (Block.ok.add holds19_89 (Block.ok.part holds19_90 0 543 (by decide +kernel))))

theorem holds18_70 : Block.ok 16 data18_70 :=
  Block.pass (b := (Block.add (Block.part data19_87 2406 1605) (Block.part data19_88 0 3536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_87 2406 1605 (by decide +kernel)) (Block.ok.part holds19_88 0 3536 (by decide +kernel)))

theorem holds18_69 : Block.ok 16 data18_69 :=
  Block.pass (b := (Block.add (Block.part data19_86 1234 2777) (Block.part data19_87 0 2406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_86 1234 2777 (by decide +kernel)) (Block.ok.part holds19_87 0 2406 (by decide +kernel)))

theorem holds18_68 : Block.ok 16 data18_68 :=
  Block.pass (b := (Block.add (Block.part data19_85 77 3934) (Block.part data19_86 0 1234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_85 77 3934 (by decide +kernel)) (Block.ok.part holds19_86 0 1234 (by decide +kernel)))

theorem holds18_67 : Block.ok 16 data18_67 :=
  Block.pass (b := (Block.add (Block.part data19_83 3018 992) (Block.add data19_84 (Block.part data19_85 0 77)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_83 3018 992 (by decide +kernel)) (Block.ok.add holds19_84 (Block.ok.part holds19_85 0 77 (by decide +kernel))))

theorem holds18_66 : Block.ok 16 data18_66 :=
  Block.pass (b := (Block.add (Block.part data19_82 2019 1992) (Block.part data19_83 0 3018))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_82 2019 1992 (by decide +kernel)) (Block.ok.part holds19_83 0 3018 (by decide +kernel)))
