module

public import PeakReview.Proofs.Press8.Part00079

/-! Terminal root 8. The kernel checks every transition on 147,411 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds39_108 : Block.ok 8 data39_108 :=
  Block.pass (b := (Block.add (Block.part data40_91 2536 1533) (Block.part data40_92 0 2142))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_91 2536 1533 (by decide +kernel)) (Block.ok.part holds40_92 0 2142 (by decide +kernel)))

theorem holds39_107 : Block.ok 8 data39_107 :=
  Block.pass (b := (Block.add (Block.part data40_90 2843 1226) (Block.part data40_91 0 2536))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_90 2843 1226 (by decide +kernel)) (Block.ok.part holds40_91 0 2536 (by decide +kernel)))

theorem holds39_106 : Block.ok 8 data39_106 :=
  Block.pass (b := (Block.add (Block.part data40_89 3139 930) (Block.part data40_90 0 2843))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_89 3139 930 (by decide +kernel)) (Block.ok.part holds40_90 0 2843 (by decide +kernel)))

theorem holds39_105 : Block.ok 8 data39_105 :=
  Block.pass (b := (Block.add (Block.part data40_88 3660 409) (Block.part data40_89 0 3139))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_88 3660 409 (by decide +kernel)) (Block.ok.part holds40_89 0 3139 (by decide +kernel)))

theorem holds39_104 : Block.ok 8 data39_104 :=
  Block.pass (b := (Block.part data40_88 100 3560)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_88 100 3560 (by decide +kernel))

theorem holds39_103 : Block.ok 8 data39_103 :=
  Block.pass (b := (Block.add (Block.part data40_87 472 3597) (Block.part data40_88 0 100))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_87 472 3597 (by decide +kernel)) (Block.ok.part holds40_88 0 100 (by decide +kernel)))

theorem holds39_102 : Block.ok 8 data39_102 :=
  Block.pass (b := (Block.add (Block.part data40_86 742 3328) (Block.part data40_87 0 472))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_86 742 3328 (by decide +kernel)) (Block.ok.part holds40_87 0 472 (by decide +kernel)))

theorem holds39_101 : Block.ok 8 data39_101 :=
  Block.pass (b := (Block.add (Block.part data40_85 1190 2879) (Block.part data40_86 0 742))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_85 1190 2879 (by decide +kernel)) (Block.ok.part holds40_86 0 742 (by decide +kernel)))

theorem holds39_100 : Block.ok 8 data39_100 :=
  Block.pass (b := (Block.add (Block.part data40_84 1475 2594) (Block.part data40_85 0 1190))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_84 1475 2594 (by decide +kernel)) (Block.ok.part holds40_85 0 1190 (by decide +kernel)))

theorem holds39_99 : Block.ok 8 data39_99 :=
  Block.pass (b := (Block.add (Block.part data40_83 1849 2220) (Block.part data40_84 0 1475))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_83 1849 2220 (by decide +kernel)) (Block.ok.part holds40_84 0 1475 (by decide +kernel)))

theorem holds39_98 : Block.ok 8 data39_98 :=
  Block.pass (b := (Block.add (Block.part data40_82 2088 1981) (Block.part data40_83 0 1849))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_82 2088 1981 (by decide +kernel)) (Block.ok.part holds40_83 0 1849 (by decide +kernel)))

theorem holds39_97 : Block.ok 8 data39_97 :=
  Block.pass (b := (Block.add (Block.part data40_81 2478 1591) (Block.part data40_82 0 2088))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_81 2478 1591 (by decide +kernel)) (Block.ok.part holds40_82 0 2088 (by decide +kernel)))

theorem holds39_96 : Block.ok 8 data39_96 :=
  Block.pass (b := (Block.add (Block.part data40_80 2902 1167) (Block.part data40_81 0 2478))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_80 2902 1167 (by decide +kernel)) (Block.ok.part holds40_81 0 2478 (by decide +kernel)))

theorem holds39_95 : Block.ok 8 data39_95 :=
  Block.pass (b := (Block.add (Block.part data40_79 3313 756) (Block.part data40_80 0 2902))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_79 3313 756 (by decide +kernel)) (Block.ok.part holds40_80 0 2902 (by decide +kernel)))

theorem holds39_94 : Block.ok 8 data39_94 :=
  Block.pass (b := (Block.add (Block.part data40_78 3779 291) (Block.part data40_79 0 3313))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_78 3779 291 (by decide +kernel)) (Block.ok.part holds40_79 0 3313 (by decide +kernel)))

theorem holds39_93 : Block.ok 8 data39_93 :=
  Block.pass (b := (Block.part data40_78 89 3690)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_78 89 3690 (by decide +kernel))

theorem holds39_92 : Block.ok 8 data39_92 :=
  Block.pass (b := (Block.add (Block.part data40_77 543 3526) (Block.part data40_78 0 89))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_77 543 3526 (by decide +kernel)) (Block.ok.part holds40_78 0 89 (by decide +kernel)))

theorem holds39_91 : Block.ok 8 data39_91 :=
  Block.pass (b := (Block.add (Block.part data40_76 911 3158) (Block.part data40_77 0 543))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_76 911 3158 (by decide +kernel)) (Block.ok.part holds40_77 0 543 (by decide +kernel)))

theorem holds39_90 : Block.ok 8 data39_90 :=
  Block.pass (b := (Block.add (Block.part data40_75 1192 2877) (Block.part data40_76 0 911))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_75 1192 2877 (by decide +kernel)) (Block.ok.part holds40_76 0 911 (by decide +kernel)))

theorem holds39_89 : Block.ok 8 data39_89 :=
  Block.pass (b := (Block.add (Block.part data40_74 1364 2705) (Block.part data40_75 0 1192))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_74 1364 2705 (by decide +kernel)) (Block.ok.part holds40_75 0 1192 (by decide +kernel)))

theorem holds39_88 : Block.ok 8 data39_88 :=
  Block.pass (b := (Block.add (Block.part data40_73 1540 2529) (Block.part data40_74 0 1364))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_73 1540 2529 (by decide +kernel)) (Block.ok.part holds40_74 0 1364 (by decide +kernel)))

theorem holds39_87 : Block.ok 8 data39_87 :=
  Block.pass (b := (Block.add (Block.part data40_72 1699 2370) (Block.part data40_73 0 1540))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_72 1699 2370 (by decide +kernel)) (Block.ok.part holds40_73 0 1540 (by decide +kernel)))

theorem holds39_86 : Block.ok 8 data39_86 :=
  Block.pass (b := (Block.add (Block.part data40_71 2014 2056) (Block.part data40_72 0 1699))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_71 2014 2056 (by decide +kernel)) (Block.ok.part holds40_72 0 1699 (by decide +kernel)))

theorem holds39_85 : Block.ok 8 data39_85 :=
  Block.pass (b := (Block.add (Block.part data40_70 2237 1832) (Block.part data40_71 0 2014))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_70 2237 1832 (by decide +kernel)) (Block.ok.part holds40_71 0 2014 (by decide +kernel)))

theorem holds39_84 : Block.ok 8 data39_84 :=
  Block.pass (b := (Block.add (Block.part data40_69 2540 1529) (Block.part data40_70 0 2237))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_69 2540 1529 (by decide +kernel)) (Block.ok.part holds40_70 0 2237 (by decide +kernel)))

theorem holds39_83 : Block.ok 8 data39_83 :=
  Block.pass (b := (Block.add (Block.part data40_68 2878 1191) (Block.part data40_69 0 2540))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_68 2878 1191 (by decide +kernel)) (Block.ok.part holds40_69 0 2540 (by decide +kernel)))

theorem holds39_82 : Block.ok 8 data39_82 :=
  Block.pass (b := (Block.add (Block.part data40_67 3470 599) (Block.part data40_68 0 2878))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_67 3470 599 (by decide +kernel)) (Block.ok.part holds40_68 0 2878 (by decide +kernel)))

theorem holds39_81 : Block.ok 8 data39_81 :=
  Block.pass (b := (Block.add (Block.part data40_66 3931 138) (Block.part data40_67 0 3470))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_66 3931 138 (by decide +kernel)) (Block.ok.part holds40_67 0 3470 (by decide +kernel)))

theorem holds39_80 : Block.ok 8 data39_80 :=
  Block.pass (b := (Block.part data40_66 453 3478)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_66 453 3478 (by decide +kernel))

theorem holds39_79 : Block.ok 8 data39_79 :=
  Block.pass (b := (Block.add (Block.part data40_65 972 3097) (Block.part data40_66 0 453))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_65 972 3097 (by decide +kernel)) (Block.ok.part holds40_66 0 453 (by decide +kernel)))

theorem holds39_78 : Block.ok 8 data39_78 :=
  Block.pass (b := (Block.add (Block.part data40_64 1488 2582) (Block.part data40_65 0 972))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_64 1488 2582 (by decide +kernel)) (Block.ok.part holds40_65 0 972 (by decide +kernel)))

theorem holds39_77 : Block.ok 8 data39_77 :=
  Block.pass (b := (Block.add (Block.part data40_63 1940 2129) (Block.part data40_64 0 1488))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_63 1940 2129 (by decide +kernel)) (Block.ok.part holds40_64 0 1488 (by decide +kernel)))

theorem holds39_76 : Block.ok 8 data39_76 :=
  Block.pass (b := (Block.add (Block.part data40_62 2455 1614) (Block.part data40_63 0 1940))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_62 2455 1614 (by decide +kernel)) (Block.ok.part holds40_63 0 1940 (by decide +kernel)))

theorem holds39_75 : Block.ok 8 data39_75 :=
  Block.pass (b := (Block.add (Block.part data40_61 2968 1101) (Block.part data40_62 0 2455))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_61 2968 1101 (by decide +kernel)) (Block.ok.part holds40_62 0 2455 (by decide +kernel)))

theorem holds39_74 : Block.ok 8 data39_74 :=
  Block.pass (b := (Block.add (Block.part data40_60 3435 634) (Block.part data40_61 0 2968))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_60 3435 634 (by decide +kernel)) (Block.ok.part holds40_61 0 2968 (by decide +kernel)))

theorem holds39_73 : Block.ok 8 data39_73 :=
  Block.pass (b := (Block.add (Block.part data40_59 3836 233) (Block.part data40_60 0 3435))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_59 3836 233 (by decide +kernel)) (Block.ok.part holds40_60 0 3435 (by decide +kernel)))
