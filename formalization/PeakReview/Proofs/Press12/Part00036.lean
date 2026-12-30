module

public import PeakReview.Proofs.Press12.Part00030

/-! Terminal root 12. The kernel checks every transition on 146,452 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds40_18 : Block.ok 12 data40_18 :=
  Block.pass (b := (Block.part data41_12 147 2516)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_12 147 2516 (by decide +kernel))

theorem holds40_17 : Block.ok 12 data40_17 :=
  Block.pass (b := (Block.add (Block.part data41_11 1597 2474) (Block.part data41_12 0 147))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_11 1597 2474 (by decide +kernel)) (Block.ok.part holds41_12 0 147 (by decide +kernel)))

theorem holds40_16 : Block.ok 12 data40_16 :=
  Block.pass (b := (Block.add (Block.part data41_10 2669 1402) (Block.part data41_11 0 1597))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_10 2669 1402 (by decide +kernel)) (Block.ok.part holds41_11 0 1597 (by decide +kernel)))

theorem holds40_15 : Block.ok 12 data40_15 :=
  Block.pass (b := (Block.add (Block.part data41_9 3362 709) (Block.part data41_10 0 2669))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_9 3362 709 (by decide +kernel)) (Block.ok.part holds41_10 0 2669 (by decide +kernel)))

theorem holds40_14 : Block.ok 12 data40_14 :=
  Block.pass (b := (Block.part data41_9 222 3140)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_9 222 3140 (by decide +kernel))

theorem holds40_13 : Block.ok 12 data40_13 :=
  Block.pass (b := (Block.add (Block.part data41_8 1252 2819) (Block.part data41_9 0 222))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_8 1252 2819 (by decide +kernel)) (Block.ok.part holds41_9 0 222 (by decide +kernel)))

theorem holds40_12 : Block.ok 12 data40_12 :=
  Block.pass (b := (Block.add (Block.part data41_7 2526 1545) (Block.part data41_8 0 1252))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_7 2526 1545 (by decide +kernel)) (Block.ok.part holds41_8 0 1252 (by decide +kernel)))

theorem holds40_11 : Block.ok 12 data40_11 :=
  Block.pass (b := (Block.add (Block.part data41_6 3635 436) (Block.part data41_7 0 2526))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_6 3635 436 (by decide +kernel)) (Block.ok.part holds41_7 0 2526 (by decide +kernel)))

theorem holds40_10 : Block.ok 12 data40_10 :=
  Block.pass (b := (Block.part data41_6 864 2771)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_6 864 2771 (by decide +kernel))

theorem holds40_9 : Block.ok 12 data40_9 :=
  Block.pass (b := (Block.add (Block.part data41_5 2332 1739) (Block.part data41_6 0 864))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_5 2332 1739 (by decide +kernel)) (Block.ok.part holds41_6 0 864 (by decide +kernel)))

theorem holds40_8 : Block.ok 12 data40_8 :=
  Block.pass (b := (Block.add (Block.part data41_4 3932 139) (Block.part data41_5 0 2332))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_4 3932 139 (by decide +kernel)) (Block.ok.part holds41_5 0 2332 (by decide +kernel)))

theorem holds40_7 : Block.ok 12 data40_7 :=
  Block.pass (b := (Block.part data41_4 1395 2537)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_4 1395 2537 (by decide +kernel))

theorem holds40_6 : Block.ok 12 data40_6 :=
  Block.pass (b := (Block.add (Block.part data41_3 2828 1243) (Block.part data41_4 0 1395))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_3 2828 1243 (by decide +kernel)) (Block.ok.part holds41_4 0 1395 (by decide +kernel)))

theorem holds40_5 : Block.ok 12 data40_5 :=
  Block.pass (b := (Block.part data41_3 181 2647)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_3 181 2647 (by decide +kernel))

theorem holds40_4 : Block.ok 12 data40_4 :=
  Block.pass (b := (Block.add (Block.part data41_2 1728 2343) (Block.part data41_3 0 181))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_2 1728 2343 (by decide +kernel)) (Block.ok.part holds41_3 0 181 (by decide +kernel)))

theorem holds40_3 : Block.ok 12 data40_3 :=
  Block.pass (b := (Block.add (Block.part data41_1 3360 711) (Block.part data41_2 0 1728))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_1 3360 711 (by decide +kernel)) (Block.ok.part holds41_2 0 1728 (by decide +kernel)))

theorem holds40_2 : Block.ok 12 data40_2 :=
  Block.pass (b := (Block.part data41_1 1017 2343)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_1 1017 2343 (by decide +kernel))

theorem holds40_1 : Block.ok 12 data40_1 :=
  Block.pass (b := (Block.add (Block.part data41_0 2824 1247) (Block.part data41_1 0 1017))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_0 2824 1247 (by decide +kernel)) (Block.ok.part holds41_1 0 1017 (by decide +kernel)))

theorem holds40_0 : Block.ok 12 data40_0 :=
  Block.pass (b := (Block.part data41_0 0 2824)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_0 0 2824 (by decide +kernel))

theorem holds39_108 : Block.ok 12 data39_108 :=
  Block.pass (b := (Block.part data40_78 2068 1985)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_78 2068 1985 (by decide +kernel))

theorem holds39_107 : Block.ok 12 data39_107 :=
  Block.pass (b := (Block.add (Block.part data40_77 3977 75) (Block.part data40_78 0 2068))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_77 3977 75 (by decide +kernel)) (Block.ok.part holds40_78 0 2068 (by decide +kernel)))

theorem holds39_106 : Block.ok 12 data39_106 :=
  Block.pass (b := (Block.part data40_77 1685 2292)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_77 1685 2292 (by decide +kernel))

theorem holds39_105 : Block.ok 12 data39_105 :=
  Block.pass (b := (Block.add (Block.part data40_76 3425 628) (Block.part data40_77 0 1685))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_76 3425 628 (by decide +kernel)) (Block.ok.part holds40_77 0 1685 (by decide +kernel)))

theorem holds39_104 : Block.ok 12 data39_104 :=
  Block.pass (b := (Block.part data40_76 883 2542)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_76 883 2542 (by decide +kernel))

theorem holds39_103 : Block.ok 12 data39_103 :=
  Block.pass (b := (Block.add (Block.part data40_75 2367 1685) (Block.part data40_76 0 883))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_75 2367 1685 (by decide +kernel)) (Block.ok.part holds40_76 0 883 (by decide +kernel)))

theorem holds39_102 : Block.ok 12 data39_102 :=
  Block.pass (b := (Block.add (Block.part data40_74 3683 370) (Block.part data40_75 0 2367))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_74 3683 370 (by decide +kernel)) (Block.ok.part holds40_75 0 2367 (by decide +kernel)))

theorem holds39_101 : Block.ok 12 data39_101 :=
  Block.pass (b := (Block.part data40_74 1112 2571)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_74 1112 2571 (by decide +kernel))

theorem holds39_100 : Block.ok 12 data39_100 :=
  Block.pass (b := (Block.add (Block.part data40_73 2490 1562) (Block.part data40_74 0 1112))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_73 2490 1562 (by decide +kernel)) (Block.ok.part holds40_74 0 1112 (by decide +kernel)))

theorem holds39_99 : Block.ok 12 data39_99 :=
  Block.pass (b := (Block.add (Block.part data40_72 3779 274) (Block.part data40_73 0 2490))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_72 3779 274 (by decide +kernel)) (Block.ok.part holds40_73 0 2490 (by decide +kernel)))

theorem holds39_98 : Block.ok 12 data39_98 :=
  Block.pass (b := (Block.part data40_72 779 3000)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_72 779 3000 (by decide +kernel))

theorem holds39_97 : Block.ok 12 data39_97 :=
  Block.pass (b := (Block.add (Block.part data40_71 1724 2328) (Block.part data40_72 0 779))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_71 1724 2328 (by decide +kernel)) (Block.ok.part holds40_72 0 779 (by decide +kernel)))

theorem holds39_96 : Block.ok 12 data39_96 :=
  Block.pass (b := (Block.add (Block.part data40_70 2732 1321) (Block.part data40_71 0 1724))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_70 2732 1321 (by decide +kernel)) (Block.ok.part holds40_71 0 1724 (by decide +kernel)))

theorem holds39_95 : Block.ok 12 data39_95 :=
  Block.pass (b := (Block.add (Block.part data40_69 3650 402) (Block.part data40_70 0 2732))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_69 3650 402 (by decide +kernel)) (Block.ok.part holds40_70 0 2732 (by decide +kernel)))

theorem holds39_94 : Block.ok 12 data39_94 :=
  Block.pass (b := (Block.part data40_69 474 3176)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_69 474 3176 (by decide +kernel))

theorem holds39_93 : Block.ok 12 data39_93 :=
  Block.pass (b := (Block.add (Block.part data40_68 1689 2364) (Block.part data40_69 0 474))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_68 1689 2364 (by decide +kernel)) (Block.ok.part holds40_69 0 474 (by decide +kernel)))

theorem holds39_92 : Block.ok 12 data39_92 :=
  Block.pass (b := (Block.add (Block.part data40_67 2899 1153) (Block.part data40_68 0 1689))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_67 2899 1153 (by decide +kernel)) (Block.ok.part holds40_68 0 1689 (by decide +kernel)))
