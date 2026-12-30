module

public import PeakReview.Proofs.Edge16S101.Part00030

/-! Terminal root 16. The kernel checks every transition on 167,942 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_78 : Block.ok 16 data18_78 :=
  Block.pass (b := (Block.add (Block.part data19_102 2032 1999) (Block.part data19_103 0 3161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_102 2032 1999 (by decide +kernel)) (Block.ok.part holds19_103 0 3161 (by decide +kernel)))

theorem holds18_77 : Block.ok 16 data18_77 :=
  Block.pass (b := (Block.add (Block.part data19_101 858 3173) (Block.part data19_102 0 2032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_101 858 3173 (by decide +kernel)) (Block.ok.part holds19_102 0 2032 (by decide +kernel)))

theorem holds18_76 : Block.ok 16 data18_76 :=
  Block.pass (b := (Block.add (Block.part data19_99 3648 383) (Block.add data19_100 (Block.part data19_101 0 858)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_99 3648 383 (by decide +kernel)) (Block.ok.add holds19_100 (Block.ok.part holds19_101 0 858 (by decide +kernel))))

theorem holds18_75 : Block.ok 16 data18_75 :=
  Block.pass (b := (Block.add (Block.part data19_98 2477 1554) (Block.part data19_99 0 3648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_98 2477 1554 (by decide +kernel)) (Block.ok.part holds19_99 0 3648 (by decide +kernel)))

theorem holds18_74 : Block.ok 16 data18_74 :=
  Block.pass (b := (Block.add (Block.part data19_97 1295 2736) (Block.part data19_98 0 2477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_97 1295 2736 (by decide +kernel)) (Block.ok.part holds19_98 0 2477 (by decide +kernel)))

theorem holds18_73 : Block.ok 16 data18_73 :=
  Block.pass (b := (Block.add (Block.part data19_96 93 3938) (Block.part data19_97 0 1295))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_96 93 3938 (by decide +kernel)) (Block.ok.part holds19_97 0 1295 (by decide +kernel)))

theorem holds18_72 : Block.ok 16 data18_72 :=
  Block.pass (b := (Block.add (Block.part data19_94 3126 905) (Block.add data19_95 (Block.part data19_96 0 93)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_94 3126 905 (by decide +kernel)) (Block.ok.add holds19_95 (Block.ok.part holds19_96 0 93 (by decide +kernel))))

theorem holds18_71 : Block.ok 16 data18_71 :=
  Block.pass (b := (Block.add (Block.part data19_93 2029 2002) (Block.part data19_94 0 3126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_93 2029 2002 (by decide +kernel)) (Block.ok.part holds19_94 0 3126 (by decide +kernel)))

theorem holds18_70 : Block.ok 16 data18_70 :=
  Block.pass (b := (Block.add (Block.part data19_92 896 3135) (Block.part data19_93 0 2029))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_92 896 3135 (by decide +kernel)) (Block.ok.part holds19_93 0 2029 (by decide +kernel)))

theorem holds18_69 : Block.ok 16 data18_69 :=
  Block.pass (b := (Block.add (Block.part data19_90 3678 352) (Block.add data19_91 (Block.part data19_92 0 896)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_90 3678 352 (by decide +kernel)) (Block.ok.add holds19_91 (Block.ok.part holds19_92 0 896 (by decide +kernel))))

theorem holds18_68 : Block.ok 16 data18_68 :=
  Block.pass (b := (Block.add (Block.part data19_89 2490 1541) (Block.part data19_90 0 3678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_89 2490 1541 (by decide +kernel)) (Block.ok.part holds19_90 0 3678 (by decide +kernel)))

theorem holds18_67 : Block.ok 16 data18_67 :=
  Block.pass (b := (Block.add (Block.part data19_88 1197 2834) (Block.part data19_89 0 2490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_88 1197 2834 (by decide +kernel)) (Block.ok.part holds19_89 0 2490 (by decide +kernel)))

theorem holds18_66 : Block.ok 16 data18_66 :=
  Block.pass (b := (Block.add (Block.part data19_86 3935 96) (Block.add data19_87 (Block.part data19_88 0 1197)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_86 3935 96 (by decide +kernel)) (Block.ok.add holds19_87 (Block.ok.part holds19_88 0 1197 (by decide +kernel))))

theorem holds18_65 : Block.ok 16 data18_65 :=
  Block.pass (b := (Block.add (Block.part data19_85 2670 1361) (Block.part data19_86 0 3935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_85 2670 1361 (by decide +kernel)) (Block.ok.part holds19_86 0 3935 (by decide +kernel)))

theorem holds18_64 : Block.ok 16 data18_64 :=
  Block.pass (b := (Block.add (Block.part data19_84 1460 2571) (Block.part data19_85 0 2670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_84 1460 2571 (by decide +kernel)) (Block.ok.part holds19_85 0 2670 (by decide +kernel)))

theorem holds18_63 : Block.ok 16 data18_63 :=
  Block.pass (b := (Block.add (Block.part data19_83 53 3978) (Block.part data19_84 0 1460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_83 53 3978 (by decide +kernel)) (Block.ok.part holds19_84 0 1460 (by decide +kernel)))

theorem holds18_62 : Block.ok 16 data18_62 :=
  Block.pass (b := (Block.add (Block.part data19_81 2798 1233) (Block.add data19_82 (Block.part data19_83 0 53)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_81 2798 1233 (by decide +kernel)) (Block.ok.add holds19_82 (Block.ok.part holds19_83 0 53 (by decide +kernel))))

theorem holds18_61 : Block.ok 16 data18_61 :=
  Block.pass (b := (Block.add (Block.part data19_80 1545 2486) (Block.part data19_81 0 2798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_80 1545 2486 (by decide +kernel)) (Block.ok.part holds19_81 0 2798 (by decide +kernel)))

theorem holds18_60 : Block.ok 16 data18_60 :=
  Block.pass (b := (Block.add (Block.part data19_79 399 3632) (Block.part data19_80 0 1545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_79 399 3632 (by decide +kernel)) (Block.ok.part holds19_80 0 1545 (by decide +kernel)))

theorem holds18_59 : Block.ok 16 data18_59 :=
  Block.pass (b := (Block.add (Block.part data19_77 3235 796) (Block.add data19_78 (Block.part data19_79 0 399)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_77 3235 796 (by decide +kernel)) (Block.ok.add holds19_78 (Block.ok.part holds19_79 0 399 (by decide +kernel))))

theorem holds18_58 : Block.ok 16 data18_58 :=
  Block.pass (b := (Block.add (Block.part data19_76 2061 1970) (Block.part data19_77 0 3235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_76 2061 1970 (by decide +kernel)) (Block.ok.part holds19_77 0 3235 (by decide +kernel)))

theorem holds18_57 : Block.ok 16 data18_57 :=
  Block.pass (b := (Block.add (Block.part data19_75 715 3315) (Block.part data19_76 0 2061))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_75 715 3315 (by decide +kernel)) (Block.ok.part holds19_76 0 2061 (by decide +kernel)))

theorem holds18_56 : Block.ok 16 data18_56 :=
  Block.pass (b := (Block.add (Block.part data19_73 3494 537) (Block.add data19_74 (Block.part data19_75 0 715)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_73 3494 537 (by decide +kernel)) (Block.ok.add holds19_74 (Block.ok.part holds19_75 0 715 (by decide +kernel))))

theorem holds18_55 : Block.ok 16 data18_55 :=
  Block.pass (b := (Block.add (Block.part data19_72 2215 1816) (Block.part data19_73 0 3494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_72 2215 1816 (by decide +kernel)) (Block.ok.part holds19_73 0 3494 (by decide +kernel)))

theorem holds18_54 : Block.ok 16 data18_54 :=
  Block.pass (b := (Block.add (Block.part data19_71 795 3236) (Block.part data19_72 0 2215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_71 795 3236 (by decide +kernel)) (Block.ok.part holds19_72 0 2215 (by decide +kernel)))

theorem holds18_53 : Block.ok 16 data18_53 :=
  Block.pass (b := (Block.add (Block.part data19_69 3480 551) (Block.add data19_70 (Block.part data19_71 0 795)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_69 3480 551 (by decide +kernel)) (Block.ok.add holds19_70 (Block.ok.part holds19_71 0 795 (by decide +kernel))))

theorem holds18_52 : Block.ok 16 data18_52 :=
  Block.pass (b := (Block.add (Block.part data19_68 2088 1943) (Block.part data19_69 0 3480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_68 2088 1943 (by decide +kernel)) (Block.ok.part holds19_69 0 3480 (by decide +kernel)))

theorem holds18_51 : Block.ok 16 data18_51 :=
  Block.pass (b := (Block.add (Block.part data19_67 780 3251) (Block.part data19_68 0 2088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_67 780 3251 (by decide +kernel)) (Block.ok.part holds19_68 0 2088 (by decide +kernel)))

theorem holds18_50 : Block.ok 16 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_65 3404 627) (Block.add data19_66 (Block.part data19_67 0 780)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_65 3404 627 (by decide +kernel)) (Block.ok.add holds19_66 (Block.ok.part holds19_67 0 780 (by decide +kernel))))

theorem holds18_49 : Block.ok 16 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_64 2050 1981) (Block.part data19_65 0 3404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_64 2050 1981 (by decide +kernel)) (Block.ok.part holds19_65 0 3404 (by decide +kernel)))

theorem holds18_48 : Block.ok 16 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_63 695 3336) (Block.part data19_64 0 2050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_63 695 3336 (by decide +kernel)) (Block.ok.part holds19_64 0 2050 (by decide +kernel)))

theorem holds18_47 : Block.ok 16 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_61 3503 528) (Block.add data19_62 (Block.part data19_63 0 695)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_61 3503 528 (by decide +kernel)) (Block.ok.add holds19_62 (Block.ok.part holds19_63 0 695 (by decide +kernel))))

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_60 2335 1695) (Block.part data19_61 0 3503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_60 2335 1695 (by decide +kernel)) (Block.ok.part holds19_61 0 3503 (by decide +kernel)))

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_59 1139 2892) (Block.part data19_60 0 2335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_59 1139 2892 (by decide +kernel)) (Block.ok.part holds19_60 0 2335 (by decide +kernel)))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_57 3922 109) (Block.add data19_58 (Block.part data19_59 0 1139)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_57 3922 109 (by decide +kernel)) (Block.ok.add holds19_58 (Block.ok.part holds19_59 0 1139 (by decide +kernel))))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_56 2625 1406) (Block.part data19_57 0 3922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_56 2625 1406 (by decide +kernel)) (Block.ok.part holds19_57 0 3922 (by decide +kernel)))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_55 1281 2750) (Block.part data19_56 0 2625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_55 1281 2750 (by decide +kernel)) (Block.ok.part holds19_56 0 2625 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_53 3819 212) (Block.add data19_54 (Block.part data19_55 0 1281)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_53 3819 212 (by decide +kernel)) (Block.ok.add holds19_54 (Block.ok.part holds19_55 0 1281 (by decide +kernel))))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_52 2449 1582) (Block.part data19_53 0 3819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 2449 1582 (by decide +kernel)) (Block.ok.part holds19_53 0 3819 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_51 1078 2953) (Block.part data19_52 0 2449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 1078 2953 (by decide +kernel)) (Block.ok.part holds19_52 0 2449 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_49 3747 284) (Block.add data19_50 (Block.part data19_51 0 1078)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 3747 284 (by decide +kernel)) (Block.ok.add holds19_50 (Block.ok.part holds19_51 0 1078 (by decide +kernel))))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_48 2267 1764) (Block.part data19_49 0 3747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 2267 1764 (by decide +kernel)) (Block.ok.part holds19_49 0 3747 (by decide +kernel)))
