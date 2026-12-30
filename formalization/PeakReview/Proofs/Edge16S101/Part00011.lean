module

public import PeakReview.Proofs.Edge16S101.Part00005

/-! Terminal root 16. The kernel checks every transition on 145,114 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_113 : Block.ok 16 data19_113 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S010.data0_7 3932 38) (Block.add Edge16S101S010.data0_8 (Block.part Edge16S101S010.data0_9 0 752)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S010.holds0_7 3932 38 (by decide +kernel)) (Block.ok.add Edge16S101S010.holds0_8 (Block.ok.part Edge16S101S010.holds0_9 0 752 (by decide +kernel))))

theorem holds19_112 : Block.ok 16 data19_112 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S010.data0_6 3222 748) (Block.part Edge16S101S010.data0_7 0 3932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S010.holds0_6 3222 748 (by decide +kernel)) (Block.ok.part Edge16S101S010.holds0_7 0 3932 (by decide +kernel)))

theorem holds19_111 : Block.ok 16 data19_111 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S010.data0_5 2643 1327) (Block.part Edge16S101S010.data0_6 0 3222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S010.holds0_5 2643 1327 (by decide +kernel)) (Block.ok.part Edge16S101S010.holds0_6 0 3222 (by decide +kernel)))

theorem holds19_110 : Block.ok 16 data19_110 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S010.data0_4 2129 1841) (Block.part Edge16S101S010.data0_5 0 2643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S010.holds0_4 2129 1841 (by decide +kernel)) (Block.ok.part Edge16S101S010.holds0_5 0 2643 (by decide +kernel)))

theorem holds19_109 : Block.ok 16 data19_109 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S010.data0_3 1447 2523) (Block.part Edge16S101S010.data0_4 0 2129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S010.holds0_3 1447 2523 (by decide +kernel)) (Block.ok.part Edge16S101S010.holds0_4 0 2129 (by decide +kernel)))

theorem holds19_108 : Block.ok 16 data19_108 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S010.data0_2 662 3308) (Block.part Edge16S101S010.data0_3 0 1447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S010.holds0_2 662 3308 (by decide +kernel)) (Block.ok.part Edge16S101S010.holds0_3 0 1447 (by decide +kernel)))

theorem holds19_107 : Block.ok 16 data19_107 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S010.data0_1 70 3900) (Block.part Edge16S101S010.data0_2 0 662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S010.holds0_1 70 3900 (by decide +kernel)) (Block.ok.part Edge16S101S010.holds0_2 0 662 (by decide +kernel)))

theorem holds19_106 : Block.ok 16 data19_106 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S009.data0_12 3454 516) (Block.add Edge16S101S010.data0_0 (Block.part Edge16S101S010.data0_1 0 70)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S009.holds0_12 3454 516 (by decide +kernel)) (Block.ok.add Edge16S101S010.holds0_0 (Block.ok.part Edge16S101S010.holds0_1 0 70 (by decide +kernel))))

theorem holds19_105 : Block.ok 16 data19_105 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S009.data0_11 2749 1221) (Block.part Edge16S101S009.data0_12 0 3454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S009.holds0_11 2749 1221 (by decide +kernel)) (Block.ok.part Edge16S101S009.holds0_12 0 3454 (by decide +kernel)))

theorem holds19_104 : Block.ok 16 data19_104 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S009.data0_10 2148 1822) (Block.part Edge16S101S009.data0_11 0 2749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S009.holds0_10 2148 1822 (by decide +kernel)) (Block.ok.part Edge16S101S009.holds0_11 0 2749 (by decide +kernel)))

theorem holds19_103 : Block.ok 16 data19_103 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S009.data0_9 1502 2468) (Block.part Edge16S101S009.data0_10 0 2148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S009.holds0_9 1502 2468 (by decide +kernel)) (Block.ok.part Edge16S101S009.holds0_10 0 2148 (by decide +kernel)))

theorem holds19_102 : Block.ok 16 data19_102 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S009.data0_8 809 3161) (Block.part Edge16S101S009.data0_9 0 1502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S009.holds0_8 809 3161 (by decide +kernel)) (Block.ok.part Edge16S101S009.holds0_9 0 1502 (by decide +kernel)))

theorem holds19_101 : Block.ok 16 data19_101 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S009.data0_7 58 3912) (Block.part Edge16S101S009.data0_8 0 809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S009.holds0_7 58 3912 (by decide +kernel)) (Block.ok.part Edge16S101S009.holds0_8 0 809 (by decide +kernel)))

theorem holds19_100 : Block.ok 16 data19_100 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S009.data0_5 3225 745) (Block.add Edge16S101S009.data0_6 (Block.part Edge16S101S009.data0_7 0 58)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S009.holds0_5 3225 745 (by decide +kernel)) (Block.ok.add Edge16S101S009.holds0_6 (Block.ok.part Edge16S101S009.holds0_7 0 58 (by decide +kernel))))

theorem holds19_99 : Block.ok 16 data19_99 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S009.data0_4 2361 1609) (Block.part Edge16S101S009.data0_5 0 3225))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S009.holds0_4 2361 1609 (by decide +kernel)) (Block.ok.part Edge16S101S009.holds0_5 0 3225 (by decide +kernel)))

theorem holds19_98 : Block.ok 16 data19_98 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S009.data0_3 1479 2491) (Block.part Edge16S101S009.data0_4 0 2361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S009.holds0_3 1479 2491 (by decide +kernel)) (Block.ok.part Edge16S101S009.holds0_4 0 2361 (by decide +kernel)))

theorem holds19_97 : Block.ok 16 data19_97 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S009.data0_2 664 3306) (Block.part Edge16S101S009.data0_3 0 1479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S009.holds0_2 664 3306 (by decide +kernel)) (Block.ok.part Edge16S101S009.holds0_3 0 1479 (by decide +kernel)))

theorem holds19_96 : Block.ok 16 data19_96 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S009.data0_0 3752 218) (Block.add Edge16S101S009.data0_1 (Block.part Edge16S101S009.data0_2 0 664)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S009.holds0_0 3752 218 (by decide +kernel)) (Block.ok.add Edge16S101S009.holds0_1 (Block.ok.part Edge16S101S009.holds0_2 0 664 (by decide +kernel))))

theorem holds19_95 : Block.ok 16 data19_95 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S008.data0_12 3028 943) (Block.part Edge16S101S009.data0_0 0 3752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S008.holds0_12 3028 943 (by decide +kernel)) (Block.ok.part Edge16S101S009.holds0_0 0 3752 (by decide +kernel)))

theorem holds19_94 : Block.ok 16 data19_94 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S008.data0_11 2249 1721) (Block.part Edge16S101S008.data0_12 0 3028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S008.holds0_11 2249 1721 (by decide +kernel)) (Block.ok.part Edge16S101S008.holds0_12 0 3028 (by decide +kernel)))

theorem holds19_93 : Block.ok 16 data19_93 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S008.data0_10 1509 2461) (Block.part Edge16S101S008.data0_11 0 2249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S008.holds0_10 1509 2461 (by decide +kernel)) (Block.ok.part Edge16S101S008.holds0_11 0 2249 (by decide +kernel)))

theorem holds19_92 : Block.ok 16 data19_92 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S008.data0_9 747 3223) (Block.part Edge16S101S008.data0_10 0 1509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S008.holds0_9 747 3223 (by decide +kernel)) (Block.ok.part Edge16S101S008.holds0_10 0 1509 (by decide +kernel)))

theorem holds19_91 : Block.ok 16 data19_91 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S008.data0_7 3861 109) (Block.add Edge16S101S008.data0_8 (Block.part Edge16S101S008.data0_9 0 747)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S008.holds0_7 3861 109 (by decide +kernel)) (Block.ok.add Edge16S101S008.holds0_8 (Block.ok.part Edge16S101S008.holds0_9 0 747 (by decide +kernel))))

theorem holds19_90 : Block.ok 16 data19_90 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S008.data0_6 3127 843) (Block.part Edge16S101S008.data0_7 0 3861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S008.holds0_6 3127 843 (by decide +kernel)) (Block.ok.part Edge16S101S008.holds0_7 0 3861 (by decide +kernel)))

theorem holds19_89 : Block.ok 16 data19_89 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S008.data0_5 2347 1623) (Block.part Edge16S101S008.data0_6 0 3127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S008.holds0_5 2347 1623 (by decide +kernel)) (Block.ok.part Edge16S101S008.holds0_6 0 3127 (by decide +kernel)))

theorem holds19_88 : Block.ok 16 data19_88 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S008.data0_4 1467 2503) (Block.part Edge16S101S008.data0_5 0 2347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S008.holds0_4 1467 2503 (by decide +kernel)) (Block.ok.part Edge16S101S008.holds0_5 0 2347 (by decide +kernel)))

theorem holds19_87 : Block.ok 16 data19_87 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S008.data0_3 642 3328) (Block.part Edge16S101S008.data0_4 0 1467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S008.holds0_3 642 3328 (by decide +kernel)) (Block.ok.part Edge16S101S008.holds0_4 0 1467 (by decide +kernel)))

theorem holds19_86 : Block.ok 16 data19_86 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S008.data0_2 63 3907) (Block.part Edge16S101S008.data0_3 0 642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S008.holds0_2 63 3907 (by decide +kernel)) (Block.ok.part Edge16S101S008.holds0_3 0 642 (by decide +kernel)))

theorem holds19_85 : Block.ok 16 data19_85 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S008.data0_0 3249 721) (Block.add Edge16S101S008.data0_1 (Block.part Edge16S101S008.data0_2 0 63)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S008.holds0_0 3249 721 (by decide +kernel)) (Block.ok.add Edge16S101S008.holds0_1 (Block.ok.part Edge16S101S008.holds0_2 0 63 (by decide +kernel))))

theorem holds19_84 : Block.ok 16 data19_84 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S007.data0_12 2385 1585) (Block.part Edge16S101S008.data0_0 0 3249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S007.holds0_12 2385 1585 (by decide +kernel)) (Block.ok.part Edge16S101S008.holds0_0 0 3249 (by decide +kernel)))

theorem holds19_83 : Block.ok 16 data19_83 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S007.data0_11 1310 2660) (Block.part Edge16S101S007.data0_12 0 2385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S007.holds0_11 1310 2660 (by decide +kernel)) (Block.ok.part Edge16S101S007.holds0_12 0 2385 (by decide +kernel)))

theorem holds19_82 : Block.ok 16 data19_82 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S007.data0_10 384 3586) (Block.part Edge16S101S007.data0_11 0 1310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S007.holds0_10 384 3586 (by decide +kernel)) (Block.ok.part Edge16S101S007.holds0_11 0 1310 (by decide +kernel)))

theorem holds19_81 : Block.ok 16 data19_81 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S007.data0_8 3356 614) (Block.add Edge16S101S007.data0_9 (Block.part Edge16S101S007.data0_10 0 384)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S007.holds0_8 3356 614 (by decide +kernel)) (Block.ok.add Edge16S101S007.holds0_9 (Block.ok.part Edge16S101S007.holds0_10 0 384 (by decide +kernel))))

theorem holds19_80 : Block.ok 16 data19_80 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S007.data0_7 2399 1571) (Block.part Edge16S101S007.data0_8 0 3356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S007.holds0_7 2399 1571 (by decide +kernel)) (Block.ok.part Edge16S101S007.holds0_8 0 3356 (by decide +kernel)))

theorem holds19_79 : Block.ok 16 data19_79 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S007.data0_6 1591 2379) (Block.part Edge16S101S007.data0_7 0 2399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S007.holds0_6 1591 2379 (by decide +kernel)) (Block.ok.part Edge16S101S007.holds0_7 0 2399 (by decide +kernel)))

theorem holds19_78 : Block.ok 16 data19_78 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S007.data0_5 618 3352) (Block.part Edge16S101S007.data0_6 0 1591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S007.holds0_5 618 3352 (by decide +kernel)) (Block.ok.part Edge16S101S007.holds0_6 0 1591 (by decide +kernel)))
