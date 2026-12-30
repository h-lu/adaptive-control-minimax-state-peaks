module

public import PeakReview.Proofs.Press8.Part00175

/-! Terminal root 8. The kernel checks every transition on 146,483 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds35_98 : Block.ok 8 data35_98 :=
  Block.pass (b := (Block.add (Block.part data36_114 1289 2780) (Block.part data36_115 0 2136))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_114 1289 2780 (by decide +kernel)) (Block.ok.part holds36_115 0 2136 (by decide +kernel)))

theorem holds35_97 : Block.ok 8 data35_97 :=
  Block.pass (b := (Block.add (Block.part data36_113 297 3771) (Block.part data36_114 0 1289))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_113 297 3771 (by decide +kernel)) (Block.ok.part holds36_114 0 1289 (by decide +kernel)))

theorem holds35_96 : Block.ok 8 data35_96 :=
  Block.pass (b := (Block.add (Block.part data36_111 3436 632) (Block.add data36_112 (Block.part data36_113 0 297)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_111 3436 632 (by decide +kernel)) (Block.ok.add holds36_112 (Block.ok.part holds36_113 0 297 (by decide +kernel))))

theorem holds35_95 : Block.ok 8 data35_95 :=
  Block.pass (b := (Block.add (Block.part data36_110 2459 1610) (Block.part data36_111 0 3436))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_110 2459 1610 (by decide +kernel)) (Block.ok.part holds36_111 0 3436 (by decide +kernel)))

theorem holds35_94 : Block.ok 8 data35_94 :=
  Block.pass (b := (Block.add (Block.part data36_109 1427 2641) (Block.part data36_110 0 2459))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_109 1427 2641 (by decide +kernel)) (Block.ok.part holds36_110 0 2459 (by decide +kernel)))

theorem holds35_93 : Block.ok 8 data35_93 :=
  Block.pass (b := (Block.add (Block.part data36_108 497 3571) (Block.part data36_109 0 1427))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_108 497 3571 (by decide +kernel)) (Block.ok.part holds36_109 0 1427 (by decide +kernel)))

theorem holds35_92 : Block.ok 8 data35_92 :=
  Block.pass (b := (Block.add (Block.part data36_106 3874 195) (Block.add data36_107 (Block.part data36_108 0 497)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_106 3874 195 (by decide +kernel)) (Block.ok.add holds36_107 (Block.ok.part holds36_108 0 497 (by decide +kernel))))

theorem holds35_91 : Block.ok 8 data35_91 :=
  Block.pass (b := (Block.add (Block.part data36_105 2932 1136) (Block.part data36_106 0 3874))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_105 2932 1136 (by decide +kernel)) (Block.ok.part holds36_106 0 3874 (by decide +kernel)))

theorem holds35_90 : Block.ok 8 data35_90 :=
  Block.pass (b := (Block.add (Block.part data36_104 2027 2041) (Block.part data36_105 0 2932))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_104 2027 2041 (by decide +kernel)) (Block.ok.part holds36_105 0 2932 (by decide +kernel)))

theorem holds35_89 : Block.ok 8 data35_89 :=
  Block.pass (b := (Block.add (Block.part data36_103 1091 2977) (Block.part data36_104 0 2027))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_103 1091 2977 (by decide +kernel)) (Block.ok.part holds36_104 0 2027 (by decide +kernel)))

theorem holds35_88 : Block.ok 8 data35_88 :=
  Block.pass (b := (Block.add (Block.part data36_102 144 3924) (Block.part data36_103 0 1091))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_102 144 3924 (by decide +kernel)) (Block.ok.part holds36_103 0 1091 (by decide +kernel)))

theorem holds35_87 : Block.ok 8 data35_87 :=
  Block.pass (b := (Block.add (Block.part data36_100 3253 815) (Block.add data36_101 (Block.part data36_102 0 144)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_100 3253 815 (by decide +kernel)) (Block.ok.add holds36_101 (Block.ok.part holds36_102 0 144 (by decide +kernel))))

theorem holds35_86 : Block.ok 8 data35_86 :=
  Block.pass (b := (Block.add (Block.part data36_99 2379 1689) (Block.part data36_100 0 3253))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_99 2379 1689 (by decide +kernel)) (Block.ok.part holds36_100 0 3253 (by decide +kernel)))

theorem holds35_85 : Block.ok 8 data35_85 :=
  Block.pass (b := (Block.add (Block.part data36_98 1572 2496) (Block.part data36_99 0 2379))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_98 1572 2496 (by decide +kernel)) (Block.ok.part holds36_99 0 2379 (by decide +kernel)))

theorem holds35_84 : Block.ok 8 data35_84 :=
  Block.pass (b := (Block.add (Block.part data36_97 792 3277) (Block.part data36_98 0 1572))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_97 792 3277 (by decide +kernel)) (Block.ok.part holds36_98 0 1572 (by decide +kernel)))

theorem holds35_83 : Block.ok 8 data35_83 :=
  Block.pass (b := (Block.add (Block.part data36_95 3978 90) (Block.add data36_96 (Block.part data36_97 0 792)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_95 3978 90 (by decide +kernel)) (Block.ok.add holds36_96 (Block.ok.part holds36_97 0 792 (by decide +kernel))))

theorem holds35_82 : Block.ok 8 data35_82 :=
  Block.pass (b := (Block.add (Block.part data36_94 3233 835) (Block.part data36_95 0 3978))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_94 3233 835 (by decide +kernel)) (Block.ok.part holds36_95 0 3978 (by decide +kernel)))

theorem holds35_81 : Block.ok 8 data35_81 :=
  Block.pass (b := (Block.add (Block.part data36_93 2539 1530) (Block.part data36_94 0 3233))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_93 2539 1530 (by decide +kernel)) (Block.ok.part holds36_94 0 3233 (by decide +kernel)))

theorem holds35_80 : Block.ok 8 data35_80 :=
  Block.pass (b := (Block.add (Block.part data36_92 1872 2196) (Block.part data36_93 0 2539))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_92 1872 2196 (by decide +kernel)) (Block.ok.part holds36_93 0 2539 (by decide +kernel)))

theorem holds35_79 : Block.ok 8 data35_79 :=
  Block.pass (b := (Block.add (Block.part data36_91 1233 2835) (Block.part data36_92 0 1872))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_91 1233 2835 (by decide +kernel)) (Block.ok.part holds36_92 0 1872 (by decide +kernel)))

theorem holds35_78 : Block.ok 8 data35_78 :=
  Block.pass (b := (Block.add (Block.part data36_90 554 3514) (Block.part data36_91 0 1233))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_90 554 3514 (by decide +kernel)) (Block.ok.part holds36_91 0 1233 (by decide +kernel)))

theorem holds35_77 : Block.ok 8 data35_77 :=
  Block.pass (b := (Block.add (Block.part data36_88 3983 85) (Block.add data36_89 (Block.part data36_90 0 554)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_88 3983 85 (by decide +kernel)) (Block.ok.add holds36_89 (Block.ok.part holds36_90 0 554 (by decide +kernel))))

theorem holds35_76 : Block.ok 8 data35_76 :=
  Block.pass (b := (Block.add (Block.part data36_87 3276 792) (Block.part data36_88 0 3983))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_87 3276 792 (by decide +kernel)) (Block.ok.part holds36_88 0 3983 (by decide +kernel)))

theorem holds35_75 : Block.ok 8 data35_75 :=
  Block.pass (b := (Block.add (Block.part data36_86 2348 1720) (Block.part data36_87 0 3276))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_86 2348 1720 (by decide +kernel)) (Block.ok.part holds36_87 0 3276 (by decide +kernel)))

theorem holds35_74 : Block.ok 8 data35_74 :=
  Block.pass (b := (Block.add (Block.part data36_85 1523 2545) (Block.part data36_86 0 2348))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_85 1523 2545 (by decide +kernel)) (Block.ok.part holds36_86 0 2348 (by decide +kernel)))

theorem holds35_73 : Block.ok 8 data35_73 :=
  Block.pass (b := (Block.add (Block.part data36_84 702 3367) (Block.part data36_85 0 1523))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_84 702 3367 (by decide +kernel)) (Block.ok.part holds36_85 0 1523 (by decide +kernel)))

theorem holds35_72 : Block.ok 8 data35_72 :=
  Block.pass (b := (Block.add (Block.part data36_82 4045 23) (Block.add data36_83 (Block.part data36_84 0 702)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_82 4045 23 (by decide +kernel)) (Block.ok.add holds36_83 (Block.ok.part holds36_84 0 702 (by decide +kernel))))

theorem holds35_71 : Block.ok 8 data35_71 :=
  Block.pass (b := (Block.add (Block.part data36_81 3382 686) (Block.part data36_82 0 4045))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_81 3382 686 (by decide +kernel)) (Block.ok.part holds36_82 0 4045 (by decide +kernel)))

theorem holds35_70 : Block.ok 8 data35_70 :=
  Block.pass (b := (Block.add (Block.part data36_80 2719 1350) (Block.part data36_81 0 3382))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_80 2719 1350 (by decide +kernel)) (Block.ok.part holds36_81 0 3382 (by decide +kernel)))

theorem holds35_69 : Block.ok 8 data35_69 :=
  Block.pass (b := (Block.add (Block.part data36_79 1967 2101) (Block.part data36_80 0 2719))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_79 1967 2101 (by decide +kernel)) (Block.ok.part holds36_80 0 2719 (by decide +kernel)))

theorem holds35_68 : Block.ok 8 data35_68 :=
  Block.pass (b := (Block.add (Block.part data36_78 1167 2901) (Block.part data36_79 0 1967))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_78 1167 2901 (by decide +kernel)) (Block.ok.part holds36_79 0 1967 (by decide +kernel)))

theorem holds35_67 : Block.ok 8 data35_67 :=
  Block.pass (b := (Block.add (Block.part data36_77 277 3791) (Block.part data36_78 0 1167))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_77 277 3791 (by decide +kernel)) (Block.ok.part holds36_78 0 1167 (by decide +kernel)))

theorem holds35_66 : Block.ok 8 data35_66 :=
  Block.pass (b := (Block.add (Block.part data36_75 3451 617) (Block.add data36_76 (Block.part data36_77 0 277)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_75 3451 617 (by decide +kernel)) (Block.ok.add holds36_76 (Block.ok.part holds36_77 0 277 (by decide +kernel))))

theorem holds35_65 : Block.ok 8 data35_65 :=
  Block.pass (b := (Block.add (Block.part data36_74 2541 1527) (Block.part data36_75 0 3451))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_74 2541 1527 (by decide +kernel)) (Block.ok.part holds36_75 0 3451 (by decide +kernel)))

theorem holds35_64 : Block.ok 8 data35_64 :=
  Block.pass (b := (Block.add (Block.part data36_73 1754 2314) (Block.part data36_74 0 2541))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_73 1754 2314 (by decide +kernel)) (Block.ok.part holds36_74 0 2541 (by decide +kernel)))

theorem holds35_63 : Block.ok 8 data35_63 :=
  Block.pass (b := (Block.add (Block.part data36_72 1004 3065) (Block.part data36_73 0 1754))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_72 1004 3065 (by decide +kernel)) (Block.ok.part holds36_73 0 1754 (by decide +kernel)))
