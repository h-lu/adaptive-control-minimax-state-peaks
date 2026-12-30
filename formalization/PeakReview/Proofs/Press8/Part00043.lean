module

public import PeakReview.Proofs.Press8.Part00037

/-! Terminal root 8. The kernel checks every transition on 146,874 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds42_1 : Block.ok 8 data42_1 :=
  Block.pass (b := (Block.add (Block.part data43_0 2907 1120) (Block.part data43_1 0 1260))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_0 2907 1120 (by decide +kernel)) (Block.ok.part holds43_1 0 1260 (by decide +kernel)))

theorem holds42_0 : Block.ok 8 data42_0 :=
  Block.pass (b := (Block.part data43_0 0 2907)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_0 0 2907 (by decide +kernel))

theorem holds41_95 : Block.ok 8 data41_95 :=
  Block.pass (b := (Block.part data42_70 1496 2598)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_70 1496 2598 (by decide +kernel))

theorem holds41_94 : Block.ok 8 data41_94 :=
  Block.pass (b := (Block.add (Block.part data42_69 2670 1423) (Block.part data42_70 0 1496))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_69 2670 1423 (by decide +kernel)) (Block.ok.part holds42_70 0 1496 (by decide +kernel)))

theorem holds41_93 : Block.ok 8 data41_93 :=
  Block.pass (b := (Block.add (Block.part data42_68 3764 329) (Block.part data42_69 0 2670))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_68 3764 329 (by decide +kernel)) (Block.ok.part holds42_69 0 2670 (by decide +kernel)))

theorem holds41_92 : Block.ok 8 data41_92 :=
  Block.pass (b := (Block.part data42_68 852 2912)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_68 852 2912 (by decide +kernel))

theorem holds41_91 : Block.ok 8 data41_91 :=
  Block.pass (b := (Block.add (Block.part data42_67 2008 2085) (Block.part data42_68 0 852))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_67 2008 2085 (by decide +kernel)) (Block.ok.part holds42_68 0 852 (by decide +kernel)))

theorem holds41_90 : Block.ok 8 data41_90 :=
  Block.pass (b := (Block.add (Block.part data42_66 2954 1139) (Block.part data42_67 0 2008))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_66 2954 1139 (by decide +kernel)) (Block.ok.part holds42_67 0 2008 (by decide +kernel)))

theorem holds41_89 : Block.ok 8 data41_89 :=
  Block.pass (b := (Block.add (Block.part data42_65 4012 82) (Block.part data42_66 0 2954))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_65 4012 82 (by decide +kernel)) (Block.ok.part holds42_66 0 2954 (by decide +kernel)))

theorem holds41_88 : Block.ok 8 data41_88 :=
  Block.pass (b := (Block.part data42_65 892 3120)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_65 892 3120 (by decide +kernel))

theorem holds41_87 : Block.ok 8 data41_87 :=
  Block.pass (b := (Block.add (Block.part data42_64 1567 2526) (Block.part data42_65 0 892))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_64 1567 2526 (by decide +kernel)) (Block.ok.part holds42_65 0 892 (by decide +kernel)))

theorem holds41_86 : Block.ok 8 data41_86 :=
  Block.pass (b := (Block.add (Block.part data42_63 2353 1740) (Block.part data42_64 0 1567))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_63 2353 1740 (by decide +kernel)) (Block.ok.part holds42_64 0 1567 (by decide +kernel)))

theorem holds41_85 : Block.ok 8 data41_85 :=
  Block.pass (b := (Block.add (Block.part data42_62 3258 835) (Block.part data42_63 0 2353))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_62 3258 835 (by decide +kernel)) (Block.ok.part holds42_63 0 2353 (by decide +kernel)))

theorem holds41_84 : Block.ok 8 data41_84 :=
  Block.pass (b := (Block.part data42_62 19 3239)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_62 19 3239 (by decide +kernel))

theorem holds41_83 : Block.ok 8 data41_83 :=
  Block.pass (b := (Block.add (Block.part data42_61 901 3192) (Block.part data42_62 0 19))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_61 901 3192 (by decide +kernel)) (Block.ok.part holds42_62 0 19 (by decide +kernel)))

theorem holds41_82 : Block.ok 8 data41_82 :=
  Block.pass (b := (Block.add (Block.part data42_60 1846 2248) (Block.part data42_61 0 901))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_60 1846 2248 (by decide +kernel)) (Block.ok.part holds42_61 0 901 (by decide +kernel)))

theorem holds41_81 : Block.ok 8 data41_81 :=
  Block.pass (b := (Block.add (Block.part data42_59 2637 1456) (Block.part data42_60 0 1846))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_59 2637 1456 (by decide +kernel)) (Block.ok.part holds42_60 0 1846 (by decide +kernel)))

theorem holds41_80 : Block.ok 8 data41_80 :=
  Block.pass (b := (Block.add (Block.part data42_58 3579 514) (Block.part data42_59 0 2637))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_58 3579 514 (by decide +kernel)) (Block.ok.part holds42_59 0 2637 (by decide +kernel)))

theorem holds41_79 : Block.ok 8 data41_79 :=
  Block.pass (b := (Block.part data42_58 315 3264)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_58 315 3264 (by decide +kernel))

theorem holds41_78 : Block.ok 8 data41_78 :=
  Block.pass (b := (Block.add (Block.part data42_57 1158 2935) (Block.part data42_58 0 315))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_57 1158 2935 (by decide +kernel)) (Block.ok.part holds42_58 0 315 (by decide +kernel)))

theorem holds41_77 : Block.ok 8 data41_77 :=
  Block.pass (b := (Block.add (Block.part data42_56 1987 2106) (Block.part data42_57 0 1158))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_56 1987 2106 (by decide +kernel)) (Block.ok.part holds42_57 0 1158 (by decide +kernel)))

theorem holds41_76 : Block.ok 8 data41_76 :=
  Block.pass (b := (Block.add (Block.part data42_55 2804 1289) (Block.part data42_56 0 1987))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_55 2804 1289 (by decide +kernel)) (Block.ok.part holds42_56 0 1987 (by decide +kernel)))

theorem holds41_75 : Block.ok 8 data41_75 :=
  Block.pass (b := (Block.add (Block.part data42_54 3693 401) (Block.part data42_55 0 2804))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_54 3693 401 (by decide +kernel)) (Block.ok.part holds42_55 0 2804 (by decide +kernel)))

theorem holds41_74 : Block.ok 8 data41_74 :=
  Block.pass (b := (Block.part data42_54 309 3384)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_54 309 3384 (by decide +kernel))

theorem holds41_73 : Block.ok 8 data41_73 :=
  Block.pass (b := (Block.add (Block.part data42_53 1005 3088) (Block.part data42_54 0 309))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_53 1005 3088 (by decide +kernel)) (Block.ok.part holds42_54 0 309 (by decide +kernel)))

theorem holds41_72 : Block.ok 8 data41_72 :=
  Block.pass (b := (Block.add (Block.part data42_52 1656 2437) (Block.part data42_53 0 1005))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_52 1656 2437 (by decide +kernel)) (Block.ok.part holds42_53 0 1005 (by decide +kernel)))

theorem holds41_71 : Block.ok 8 data41_71 :=
  Block.pass (b := (Block.add (Block.part data42_51 2266 1827) (Block.part data42_52 0 1656))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_51 2266 1827 (by decide +kernel)) (Block.ok.part holds42_52 0 1656 (by decide +kernel)))

theorem holds41_70 : Block.ok 8 data41_70 :=
  Block.pass (b := (Block.add (Block.part data42_50 2980 1113) (Block.part data42_51 0 2266))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_50 2980 1113 (by decide +kernel)) (Block.ok.part holds42_51 0 2266 (by decide +kernel)))

theorem holds41_69 : Block.ok 8 data41_69 :=
  Block.pass (b := (Block.add (Block.part data42_49 3633 461) (Block.part data42_50 0 2980))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_49 3633 461 (by decide +kernel)) (Block.ok.part holds42_50 0 2980 (by decide +kernel)))

theorem holds41_68 : Block.ok 8 data41_68 :=
  Block.pass (b := (Block.part data42_49 301 3332)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_49 301 3332 (by decide +kernel))

theorem holds41_67 : Block.ok 8 data41_67 :=
  Block.pass (b := (Block.add (Block.part data42_48 1362 2731) (Block.part data42_49 0 301))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_48 1362 2731 (by decide +kernel)) (Block.ok.part holds42_49 0 301 (by decide +kernel)))

theorem holds41_66 : Block.ok 8 data41_66 :=
  Block.pass (b := (Block.add (Block.part data42_47 2375 1718) (Block.part data42_48 0 1362))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_47 2375 1718 (by decide +kernel)) (Block.ok.part holds42_48 0 1362 (by decide +kernel)))

theorem holds41_65 : Block.ok 8 data41_65 :=
  Block.pass (b := (Block.add (Block.part data42_46 3377 716) (Block.part data42_47 0 2375))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_46 3377 716 (by decide +kernel)) (Block.ok.part holds42_47 0 2375 (by decide +kernel)))

theorem holds41_64 : Block.ok 8 data41_64 :=
  Block.pass (b := (Block.part data42_46 303 3074)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_46 303 3074 (by decide +kernel))

theorem holds41_63 : Block.ok 8 data41_63 :=
  Block.pass (b := (Block.add (Block.part data42_45 1432 2661) (Block.part data42_46 0 303))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_45 1432 2661 (by decide +kernel)) (Block.ok.part holds42_46 0 303 (by decide +kernel)))

theorem holds41_62 : Block.ok 8 data41_62 :=
  Block.pass (b := (Block.add (Block.part data42_44 2844 1249) (Block.part data42_45 0 1432))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_44 2844 1249 (by decide +kernel)) (Block.ok.part holds42_45 0 1432 (by decide +kernel)))
