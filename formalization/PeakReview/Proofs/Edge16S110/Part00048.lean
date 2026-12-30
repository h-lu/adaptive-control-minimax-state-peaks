module

public import PeakReview.Proofs.Edge16S110.Part00041

/-! Terminal root 16. The kernel checks every transition on 168,330 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_22 617 3403) (Block.part data19_23 0 1576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 617 3403 (by decide +kernel)) (Block.ok.part holds19_23 0 1576 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_20 3676 345) (Block.add data19_21 (Block.part data19_22 0 617)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 3676 345 (by decide +kernel)) (Block.ok.add holds19_21 (Block.ok.part holds19_22 0 617 (by decide +kernel))))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_19 2708 1313) (Block.part data19_20 0 3676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 2708 1313 (by decide +kernel)) (Block.ok.part holds19_20 0 3676 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_18 1735 2286) (Block.part data19_19 0 2708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 1735 2286 (by decide +kernel)) (Block.ok.part holds19_19 0 2708 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_17 722 3299) (Block.part data19_18 0 1735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 722 3299 (by decide +kernel)) (Block.ok.part holds19_18 0 1735 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_15 3838 183) (Block.add data19_16 (Block.part data19_17 0 722)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 3838 183 (by decide +kernel)) (Block.ok.add holds19_16 (Block.ok.part holds19_17 0 722 (by decide +kernel))))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_14 2985 1036) (Block.part data19_15 0 3838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2985 1036 (by decide +kernel)) (Block.ok.part holds19_15 0 3838 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_13 1998 2023) (Block.part data19_14 0 2985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 1998 2023 (by decide +kernel)) (Block.ok.part holds19_14 0 2985 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_12 979 3042) (Block.part data19_13 0 1998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 979 3042 (by decide +kernel)) (Block.ok.part holds19_13 0 1998 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_10 3833 188) (Block.add data19_11 (Block.part data19_12 0 979)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 3833 188 (by decide +kernel)) (Block.ok.add holds19_11 (Block.ok.part holds19_12 0 979 (by decide +kernel))))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_9 2889 1132) (Block.part data19_10 0 3833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 2889 1132 (by decide +kernel)) (Block.ok.part holds19_10 0 3833 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_8 2071 1950) (Block.part data19_9 0 2889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 2071 1950 (by decide +kernel)) (Block.ok.part holds19_9 0 2889 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_7 1176 2845) (Block.part data19_8 0 2071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 1176 2845 (by decide +kernel)) (Block.ok.part holds19_8 0 2071 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_6 285 3736) (Block.part data19_7 0 1176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 285 3736 (by decide +kernel)) (Block.ok.part holds19_7 0 1176 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 3288 733) (Block.add data19_5 (Block.part data19_6 0 285)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3288 733 (by decide +kernel)) (Block.ok.add holds19_5 (Block.ok.part holds19_6 0 285 (by decide +kernel))))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 2260 1761) (Block.part data19_4 0 3288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2260 1761 (by decide +kernel)) (Block.ok.part holds19_4 0 3288 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 1487 2534) (Block.part data19_3 0 2260))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1487 2534 (by decide +kernel)) (Block.ok.part holds19_3 0 2260 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 717 3304) (Block.part data19_2 0 1487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 717 3304 (by decide +kernel)) (Block.ok.part holds19_2 0 1487 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 717 (by decide +kernel)))

theorem holds17_84 : Block.ok 16 data17_84 :=
  Block.pass (b := (Block.add (Block.part data18_114 2308 1691) data18_115)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_114 2308 1691 (by decide +kernel)) holds18_115)

theorem holds17_83 : Block.ok 16 data17_83 :=
  Block.pass (b := (Block.add (Block.part data18_113 605 3395) (Block.part data18_114 0 2308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_113 605 3395 (by decide +kernel)) (Block.ok.part holds18_114 0 2308 (by decide +kernel)))

theorem holds17_82 : Block.ok 16 data17_82 :=
  Block.pass (b := (Block.add (Block.part data18_111 2823 1176) (Block.add data18_112 (Block.part data18_113 0 605)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_111 2823 1176 (by decide +kernel)) (Block.ok.add holds18_112 (Block.ok.part holds18_113 0 605 (by decide +kernel))))

theorem holds17_81 : Block.ok 16 data17_81 :=
  Block.pass (b := (Block.add (Block.part data18_110 978 3022) (Block.part data18_111 0 2823))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_110 978 3022 (by decide +kernel)) (Block.ok.part holds18_111 0 2823 (by decide +kernel)))

theorem holds17_80 : Block.ok 16 data17_80 :=
  Block.pass (b := (Block.add (Block.part data18_108 3103 896) (Block.add data18_109 (Block.part data18_110 0 978)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_108 3103 896 (by decide +kernel)) (Block.ok.add holds18_109 (Block.ok.part holds18_110 0 978 (by decide +kernel))))

theorem holds17_79 : Block.ok 16 data17_79 :=
  Block.pass (b := (Block.add (Block.part data18_107 1107 2893) (Block.part data18_108 0 3103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_107 1107 2893 (by decide +kernel)) (Block.ok.part holds18_108 0 3103 (by decide +kernel)))

theorem holds17_78 : Block.ok 16 data17_78 :=
  Block.pass (b := (Block.add (Block.part data18_105 3251 748) (Block.add data18_106 (Block.part data18_107 0 1107)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_105 3251 748 (by decide +kernel)) (Block.ok.add holds18_106 (Block.ok.part holds18_107 0 1107 (by decide +kernel))))

theorem holds17_77 : Block.ok 16 data17_77 :=
  Block.pass (b := (Block.add (Block.part data18_104 1523 2477) (Block.part data18_105 0 3251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_104 1523 2477 (by decide +kernel)) (Block.ok.part holds18_105 0 3251 (by decide +kernel)))

theorem holds17_76 : Block.ok 16 data17_76 :=
  Block.pass (b := (Block.add (Block.part data18_102 3632 367) (Block.add data18_103 (Block.part data18_104 0 1523)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_102 3632 367 (by decide +kernel)) (Block.ok.add holds18_103 (Block.ok.part holds18_104 0 1523 (by decide +kernel))))

theorem holds17_75 : Block.ok 16 data17_75 :=
  Block.pass (b := (Block.add (Block.part data18_101 2005 1995) (Block.part data18_102 0 3632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_101 2005 1995 (by decide +kernel)) (Block.ok.part holds18_102 0 3632 (by decide +kernel)))

theorem holds17_74 : Block.ok 16 data17_74 :=
  Block.pass (b := (Block.add (Block.part data18_100 343 3656) (Block.part data18_101 0 2005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_100 343 3656 (by decide +kernel)) (Block.ok.part holds18_101 0 2005 (by decide +kernel)))

theorem holds17_73 : Block.ok 16 data17_73 :=
  Block.pass (b := (Block.add (Block.part data18_98 2500 1500) (Block.add data18_99 (Block.part data18_100 0 343)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_98 2500 1500 (by decide +kernel)) (Block.ok.add holds18_99 (Block.ok.part holds18_100 0 343 (by decide +kernel))))

theorem holds17_72 : Block.ok 16 data17_72 :=
  Block.pass (b := (Block.add (Block.part data18_97 694 3305) (Block.part data18_98 0 2500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_97 694 3305 (by decide +kernel)) (Block.ok.part holds18_98 0 2500 (by decide +kernel)))

theorem holds17_71 : Block.ok 16 data17_71 :=
  Block.pass (b := (Block.add (Block.part data18_95 2941 1059) (Block.add data18_96 (Block.part data18_97 0 694)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_95 2941 1059 (by decide +kernel)) (Block.ok.add holds18_96 (Block.ok.part holds18_97 0 694 (by decide +kernel))))

theorem holds17_70 : Block.ok 16 data17_70 :=
  Block.pass (b := (Block.add (Block.part data18_94 1039 2960) (Block.part data18_95 0 2941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_94 1039 2960 (by decide +kernel)) (Block.ok.part holds18_95 0 2941 (by decide +kernel)))

theorem holds17_69 : Block.ok 16 data17_69 :=
  Block.pass (b := (Block.add (Block.part data18_92 3233 767) (Block.add data18_93 (Block.part data18_94 0 1039)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_92 3233 767 (by decide +kernel)) (Block.ok.add holds18_93 (Block.ok.part holds18_94 0 1039 (by decide +kernel))))

theorem holds17_68 : Block.ok 16 data17_68 :=
  Block.pass (b := (Block.add (Block.part data18_91 1458 2541) (Block.part data18_92 0 3233))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_91 1458 2541 (by decide +kernel)) (Block.ok.part holds18_92 0 3233 (by decide +kernel)))

theorem holds17_67 : Block.ok 16 data17_67 :=
  Block.pass (b := (Block.add (Block.part data18_89 3656 344) (Block.add data18_90 (Block.part data18_91 0 1458)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_89 3656 344 (by decide +kernel)) (Block.ok.add holds18_90 (Block.ok.part holds18_91 0 1458 (by decide +kernel))))

theorem holds17_66 : Block.ok 16 data17_66 :=
  Block.pass (b := (Block.add (Block.part data18_88 1785 2214) (Block.part data18_89 0 3656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_88 1785 2214 (by decide +kernel)) (Block.ok.part holds18_89 0 3656 (by decide +kernel)))

theorem holds17_65 : Block.ok 16 data17_65 :=
  Block.pass (b := (Block.add (Block.part data18_86 3910 90) (Block.add data18_87 (Block.part data18_88 0 1785)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_86 3910 90 (by decide +kernel)) (Block.ok.add holds18_87 (Block.ok.part holds18_88 0 1785 (by decide +kernel))))

theorem holds17_64 : Block.ok 16 data17_64 :=
  Block.pass (b := (Block.add (Block.part data18_85 2267 1732) (Block.part data18_86 0 3910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_85 2267 1732 (by decide +kernel)) (Block.ok.part holds18_86 0 3910 (by decide +kernel)))

theorem holds17_63 : Block.ok 16 data17_63 :=
  Block.pass (b := (Block.add (Block.part data18_84 550 3450) (Block.part data18_85 0 2267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_84 550 3450 (by decide +kernel)) (Block.ok.part holds18_85 0 2267 (by decide +kernel)))

theorem holds17_62 : Block.ok 16 data17_62 :=
  Block.pass (b := (Block.add (Block.part data18_82 2661 1338) (Block.add data18_83 (Block.part data18_84 0 550)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_82 2661 1338 (by decide +kernel)) (Block.ok.add holds18_83 (Block.ok.part holds18_84 0 550 (by decide +kernel))))
