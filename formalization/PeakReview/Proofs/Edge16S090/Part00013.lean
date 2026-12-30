module

public import PeakReview.Proofs.Edge16S090.Part00006

/-! Terminal root 16. The kernel checks every transition on 167,279 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_24 : Block.ok 16 data25_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S001.data0_7 1623 2327) (Block.part Edge16S090S001.data0_8 0 1322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S001.holds0_7 1623 2327 (by decide +kernel)) (Block.ok.part Edge16S090S001.holds0_8 0 1322 (by decide +kernel)))

theorem holds25_23 : Block.ok 16 data25_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S001.data0_6 1863 2086) (Block.part Edge16S090S001.data0_7 0 1623))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S001.holds0_6 1863 2086 (by decide +kernel)) (Block.ok.part Edge16S090S001.holds0_7 0 1623 (by decide +kernel)))

theorem holds25_22 : Block.ok 16 data25_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S001.data0_5 2275 1675) (Block.part Edge16S090S001.data0_6 0 1863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S001.holds0_5 2275 1675 (by decide +kernel)) (Block.ok.part Edge16S090S001.holds0_6 0 1863 (by decide +kernel)))

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S001.data0_4 2599 1350) (Block.part Edge16S090S001.data0_5 0 2275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S001.holds0_4 2599 1350 (by decide +kernel)) (Block.ok.part Edge16S090S001.holds0_5 0 2275 (by decide +kernel)))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S001.data0_3 2918 1032) (Block.part Edge16S090S001.data0_4 0 2599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S001.holds0_3 2918 1032 (by decide +kernel)) (Block.ok.part Edge16S090S001.holds0_4 0 2599 (by decide +kernel)))

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S001.data0_2 3215 734) (Block.part Edge16S090S001.data0_3 0 2918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S001.holds0_2 3215 734 (by decide +kernel)) (Block.ok.part Edge16S090S001.holds0_3 0 2918 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S001.data0_1 3667 283) (Block.part Edge16S090S001.data0_2 0 3215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S001.holds0_1 3667 283 (by decide +kernel)) (Block.ok.part Edge16S090S001.holds0_2 0 3215 (by decide +kernel)))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.part Edge16S090S001.data0_1 21 3646)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S090S001.holds0_1 21 3646 (by decide +kernel))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S001.data0_0 320 3629) (Block.part Edge16S090S001.data0_1 0 21))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S001.holds0_0 320 3629 (by decide +kernel)) (Block.ok.part Edge16S090S001.holds0_1 0 21 (by decide +kernel)))

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S000.data0_12 782 3168) (Block.part Edge16S090S001.data0_0 0 320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S000.holds0_12 782 3168 (by decide +kernel)) (Block.ok.part Edge16S090S001.holds0_0 0 320 (by decide +kernel)))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S000.data0_11 1079 2870) (Block.part Edge16S090S000.data0_12 0 782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S000.holds0_11 1079 2870 (by decide +kernel)) (Block.ok.part Edge16S090S000.holds0_12 0 782 (by decide +kernel)))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S000.data0_10 1579 2371) (Block.part Edge16S090S000.data0_11 0 1079))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S000.holds0_10 1579 2371 (by decide +kernel)) (Block.ok.part Edge16S090S000.holds0_11 0 1079 (by decide +kernel)))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S000.data0_9 2121 1828) (Block.part Edge16S090S000.data0_10 0 1579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S000.holds0_9 2121 1828 (by decide +kernel)) (Block.ok.part Edge16S090S000.holds0_10 0 1579 (by decide +kernel)))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S000.data0_8 2780 1170) (Block.part Edge16S090S000.data0_9 0 2121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S000.holds0_8 2780 1170 (by decide +kernel)) (Block.ok.part Edge16S090S000.holds0_9 0 2121 (by decide +kernel)))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S000.data0_7 3519 430) (Block.part Edge16S090S000.data0_8 0 2780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S000.holds0_7 3519 430 (by decide +kernel)) (Block.ok.part Edge16S090S000.holds0_8 0 2780 (by decide +kernel)))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.part Edge16S090S000.data0_7 336 3183)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S090S000.holds0_7 336 3183 (by decide +kernel))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S000.data0_6 1029 2921) (Block.part Edge16S090S000.data0_7 0 336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S000.holds0_6 1029 2921 (by decide +kernel)) (Block.ok.part Edge16S090S000.holds0_7 0 336 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S000.data0_5 1816 2133) (Block.part Edge16S090S000.data0_6 0 1029))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S000.holds0_5 1816 2133 (by decide +kernel)) (Block.ok.part Edge16S090S000.holds0_6 0 1029 (by decide +kernel)))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S000.data0_4 2728 1222) (Block.part Edge16S090S000.data0_5 0 1816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S000.holds0_4 2728 1222 (by decide +kernel)) (Block.ok.part Edge16S090S000.holds0_5 0 1816 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S000.data0_3 3440 509) (Block.part Edge16S090S000.data0_4 0 2728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S000.holds0_3 3440 509 (by decide +kernel)) (Block.ok.part Edge16S090S000.holds0_4 0 2728 (by decide +kernel)))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.part Edge16S090S000.data0_3 185 3255)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S090S000.holds0_3 185 3255 (by decide +kernel))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S000.data0_2 1007 2943) (Block.part Edge16S090S000.data0_3 0 185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S000.holds0_2 1007 2943 (by decide +kernel)) (Block.ok.part Edge16S090S000.holds0_3 0 185 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S000.data0_1 1816 2133) (Block.part Edge16S090S000.data0_2 0 1007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S000.holds0_1 1816 2133 (by decide +kernel)) (Block.ok.part Edge16S090S000.holds0_2 0 1007 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S000.data0_0 2690 1259) (Block.part Edge16S090S000.data0_1 0 1816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S000.holds0_0 2690 1259 (by decide +kernel)) (Block.ok.part Edge16S090S000.holds0_1 0 1816 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part Edge16S090S000.data0_0 0 2690)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S090S000.holds0_0 0 2690 (by decide +kernel))

theorem holds24_59 : Block.ok 16 data24_59 :=
  Block.pass (b := (Block.add (Block.part data25_65 2998 983) data25_66)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_65 2998 983 (by decide +kernel)) holds25_66)

theorem holds24_58 : Block.ok 16 data24_58 :=
  Block.pass (b := (Block.add (Block.part data25_64 1898 2083) (Block.part data25_65 0 2998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_64 1898 2083 (by decide +kernel)) (Block.ok.part holds25_65 0 2998 (by decide +kernel)))

theorem holds24_57 : Block.ok 16 data24_57 :=
  Block.pass (b := (Block.add (Block.part data25_63 815 3166) (Block.part data25_64 0 1898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_63 815 3166 (by decide +kernel)) (Block.ok.part holds25_64 0 1898 (by decide +kernel)))

theorem holds24_56 : Block.ok 16 data24_56 :=
  Block.pass (b := (Block.add (Block.part data25_61 3910 71) (Block.add data25_62 (Block.part data25_63 0 815)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_61 3910 71 (by decide +kernel)) (Block.ok.add holds25_62 (Block.ok.part holds25_63 0 815 (by decide +kernel))))

theorem holds24_55 : Block.ok 16 data24_55 :=
  Block.pass (b := (Block.add (Block.part data25_60 3083 898) (Block.part data25_61 0 3910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_60 3083 898 (by decide +kernel)) (Block.ok.part holds25_61 0 3910 (by decide +kernel)))

theorem holds24_54 : Block.ok 16 data24_54 :=
  Block.pass (b := (Block.add (Block.part data25_59 2266 1715) (Block.part data25_60 0 3083))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_59 2266 1715 (by decide +kernel)) (Block.ok.part holds25_60 0 3083 (by decide +kernel)))

theorem holds24_53 : Block.ok 16 data24_53 :=
  Block.pass (b := (Block.add (Block.part data25_58 1400 2581) (Block.part data25_59 0 2266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_58 1400 2581 (by decide +kernel)) (Block.ok.part holds25_59 0 2266 (by decide +kernel)))

theorem holds24_52 : Block.ok 16 data24_52 :=
  Block.pass (b := (Block.add (Block.part data25_57 578 3403) (Block.part data25_58 0 1400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_57 578 3403 (by decide +kernel)) (Block.ok.part holds25_58 0 1400 (by decide +kernel)))

theorem holds24_51 : Block.ok 16 data24_51 :=
  Block.pass (b := (Block.add (Block.part data25_55 3663 318) (Block.add data25_56 (Block.part data25_57 0 578)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_55 3663 318 (by decide +kernel)) (Block.ok.add holds25_56 (Block.ok.part holds25_57 0 578 (by decide +kernel))))

theorem holds24_50 : Block.ok 16 data24_50 :=
  Block.pass (b := (Block.add (Block.part data25_54 2982 999) (Block.part data25_55 0 3663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_54 2982 999 (by decide +kernel)) (Block.ok.part holds25_55 0 3663 (by decide +kernel)))

theorem holds24_49 : Block.ok 16 data24_49 :=
  Block.pass (b := (Block.add (Block.part data25_53 2335 1646) (Block.part data25_54 0 2982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_53 2335 1646 (by decide +kernel)) (Block.ok.part holds25_54 0 2982 (by decide +kernel)))

theorem holds24_48 : Block.ok 16 data24_48 :=
  Block.pass (b := (Block.add (Block.part data25_52 1597 2384) (Block.part data25_53 0 2335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_52 1597 2384 (by decide +kernel)) (Block.ok.part holds25_53 0 2335 (by decide +kernel)))

theorem holds24_47 : Block.ok 16 data24_47 :=
  Block.pass (b := (Block.add (Block.part data25_51 1041 2940) (Block.part data25_52 0 1597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_51 1041 2940 (by decide +kernel)) (Block.ok.part holds25_52 0 1597 (by decide +kernel)))

theorem holds24_46 : Block.ok 16 data24_46 :=
  Block.pass (b := (Block.add (Block.part data25_50 303 3678) (Block.part data25_51 0 1041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_50 303 3678 (by decide +kernel)) (Block.ok.part holds25_51 0 1041 (by decide +kernel)))

theorem holds24_45 : Block.ok 16 data24_45 :=
  Block.pass (b := (Block.add (Block.part data25_48 3498 483) (Block.add data25_49 (Block.part data25_50 0 303)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_48 3498 483 (by decide +kernel)) (Block.ok.add holds25_49 (Block.ok.part holds25_50 0 303 (by decide +kernel))))

theorem holds24_44 : Block.ok 16 data24_44 :=
  Block.pass (b := (Block.add (Block.part data25_47 2736 1245) (Block.part data25_48 0 3498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_47 2736 1245 (by decide +kernel)) (Block.ok.part holds25_48 0 3498 (by decide +kernel)))

theorem holds24_43 : Block.ok 16 data24_43 :=
  Block.pass (b := (Block.add (Block.part data25_46 1960 2021) (Block.part data25_47 0 2736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_46 1960 2021 (by decide +kernel)) (Block.ok.part holds25_47 0 2736 (by decide +kernel)))
