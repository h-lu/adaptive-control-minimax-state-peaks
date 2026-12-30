module

public import PeakReview.Proofs.Edge16S110.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,880 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_112 : Block.ok 16 data19_112 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S010.data0_8 1573 2365) (Block.part Edge16S110S010.data0_9 0 2929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S010.holds0_8 1573 2365 (by decide +kernel)) (Block.ok.part Edge16S110S010.holds0_9 0 2929 (by decide +kernel)))

theorem holds19_111 : Block.ok 16 data19_111 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S010.data0_7 202 3736) (Block.part Edge16S110S010.data0_8 0 1573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S010.holds0_7 202 3736 (by decide +kernel)) (Block.ok.part Edge16S110S010.holds0_8 0 1573 (by decide +kernel)))

theorem holds19_110 : Block.ok 16 data19_110 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S010.data0_5 2712 1226) (Block.add Edge16S110S010.data0_6 (Block.part Edge16S110S010.data0_7 0 202)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S010.holds0_5 2712 1226 (by decide +kernel)) (Block.ok.add Edge16S110S010.holds0_6 (Block.ok.part Edge16S110S010.holds0_7 0 202 (by decide +kernel))))

theorem holds19_109 : Block.ok 16 data19_109 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S010.data0_4 1188 2750) (Block.part Edge16S110S010.data0_5 0 2712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S010.holds0_4 1188 2750 (by decide +kernel)) (Block.ok.part Edge16S110S010.holds0_5 0 2712 (by decide +kernel)))

theorem holds19_108 : Block.ok 16 data19_108 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S010.data0_2 3658 280) (Block.add Edge16S110S010.data0_3 (Block.part Edge16S110S010.data0_4 0 1188)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S010.holds0_2 3658 280 (by decide +kernel)) (Block.ok.add Edge16S110S010.holds0_3 (Block.ok.part Edge16S110S010.holds0_4 0 1188 (by decide +kernel))))

theorem holds19_107 : Block.ok 16 data19_107 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S010.data0_1 2436 1502) (Block.part Edge16S110S010.data0_2 0 3658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S010.holds0_1 2436 1502 (by decide +kernel)) (Block.ok.part Edge16S110S010.holds0_2 0 3658 (by decide +kernel)))

theorem holds19_106 : Block.ok 16 data19_106 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S010.data0_0 1161 2776) (Block.part Edge16S110S010.data0_1 0 2436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S010.holds0_0 1161 2776 (by decide +kernel)) (Block.ok.part Edge16S110S010.holds0_1 0 2436 (by decide +kernel)))

theorem holds19_105 : Block.ok 16 data19_105 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S009.data0_11 3782 156) (Block.add Edge16S110S009.data0_12 (Block.part Edge16S110S010.data0_0 0 1161)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S009.holds0_11 3782 156 (by decide +kernel)) (Block.ok.add Edge16S110S009.holds0_12 (Block.ok.part Edge16S110S010.holds0_0 0 1161 (by decide +kernel))))

theorem holds19_104 : Block.ok 16 data19_104 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S009.data0_10 2515 1423) (Block.part Edge16S110S009.data0_11 0 3782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S009.holds0_10 2515 1423 (by decide +kernel)) (Block.ok.part Edge16S110S009.holds0_11 0 3782 (by decide +kernel)))

theorem holds19_103 : Block.ok 16 data19_103 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S009.data0_9 1232 2706) (Block.part Edge16S110S009.data0_10 0 2515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S009.holds0_9 1232 2706 (by decide +kernel)) (Block.ok.part Edge16S110S009.holds0_10 0 2515 (by decide +kernel)))

theorem holds19_102 : Block.ok 16 data19_102 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S009.data0_7 3909 29) (Block.add Edge16S110S009.data0_8 (Block.part Edge16S110S009.data0_9 0 1232)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S009.holds0_7 3909 29 (by decide +kernel)) (Block.ok.add Edge16S110S009.holds0_8 (Block.ok.part Edge16S110S009.holds0_9 0 1232 (by decide +kernel))))

theorem holds19_101 : Block.ok 16 data19_101 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S009.data0_6 2564 1374) (Block.part Edge16S110S009.data0_7 0 3909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S009.holds0_6 2564 1374 (by decide +kernel)) (Block.ok.part Edge16S110S009.holds0_7 0 3909 (by decide +kernel)))

theorem holds19_100 : Block.ok 16 data19_100 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S009.data0_5 1186 2752) (Block.part Edge16S110S009.data0_6 0 2564))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S009.holds0_5 1186 2752 (by decide +kernel)) (Block.ok.part Edge16S110S009.holds0_6 0 2564 (by decide +kernel)))

theorem holds19_99 : Block.ok 16 data19_99 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S009.data0_3 3867 71) (Block.add Edge16S110S009.data0_4 (Block.part Edge16S110S009.data0_5 0 1186)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S009.holds0_3 3867 71 (by decide +kernel)) (Block.ok.add Edge16S110S009.holds0_4 (Block.ok.part Edge16S110S009.holds0_5 0 1186 (by decide +kernel))))

theorem holds19_98 : Block.ok 16 data19_98 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S009.data0_2 2500 1438) (Block.part Edge16S110S009.data0_3 0 3867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S009.holds0_2 2500 1438 (by decide +kernel)) (Block.ok.part Edge16S110S009.holds0_3 0 3867 (by decide +kernel)))

theorem holds19_97 : Block.ok 16 data19_97 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S009.data0_1 1240 2698) (Block.part Edge16S110S009.data0_2 0 2500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S009.holds0_1 1240 2698 (by decide +kernel)) (Block.ok.part Edge16S110S009.holds0_2 0 2500 (by decide +kernel)))

theorem holds19_96 : Block.ok 16 data19_96 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S008.data0_12 3747 191) (Block.add Edge16S110S009.data0_0 (Block.part Edge16S110S009.data0_1 0 1240)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S008.holds0_12 3747 191 (by decide +kernel)) (Block.ok.add Edge16S110S009.holds0_0 (Block.ok.part Edge16S110S009.holds0_1 0 1240 (by decide +kernel))))

theorem holds19_95 : Block.ok 16 data19_95 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S008.data0_11 2406 1532) (Block.part Edge16S110S008.data0_12 0 3747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S008.holds0_11 2406 1532 (by decide +kernel)) (Block.ok.part Edge16S110S008.holds0_12 0 3747 (by decide +kernel)))

theorem holds19_94 : Block.ok 16 data19_94 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S008.data0_10 1047 2891) (Block.part Edge16S110S008.data0_11 0 2406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S008.holds0_10 1047 2891 (by decide +kernel)) (Block.ok.part Edge16S110S008.holds0_11 0 2406 (by decide +kernel)))

theorem holds19_93 : Block.ok 16 data19_93 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S008.data0_8 3762 176) (Block.add Edge16S110S008.data0_9 (Block.part Edge16S110S008.data0_10 0 1047)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S008.holds0_8 3762 176 (by decide +kernel)) (Block.ok.add Edge16S110S008.holds0_9 (Block.ok.part Edge16S110S008.holds0_10 0 1047 (by decide +kernel))))

theorem holds19_92 : Block.ok 16 data19_92 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S008.data0_7 2519 1419) (Block.part Edge16S110S008.data0_8 0 3762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S008.holds0_7 2519 1419 (by decide +kernel)) (Block.ok.part Edge16S110S008.holds0_8 0 3762 (by decide +kernel)))

theorem holds19_91 : Block.ok 16 data19_91 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S008.data0_6 1187 2750) (Block.part Edge16S110S008.data0_7 0 2519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S008.holds0_6 1187 2750 (by decide +kernel)) (Block.ok.part Edge16S110S008.holds0_7 0 2519 (by decide +kernel)))

theorem holds19_90 : Block.ok 16 data19_90 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S008.data0_4 3785 153) (Block.add Edge16S110S008.data0_5 (Block.part Edge16S110S008.data0_6 0 1187)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S008.holds0_4 3785 153 (by decide +kernel)) (Block.ok.add Edge16S110S008.holds0_5 (Block.ok.part Edge16S110S008.holds0_6 0 1187 (by decide +kernel))))

theorem holds19_89 : Block.ok 16 data19_89 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S008.data0_3 2449 1489) (Block.part Edge16S110S008.data0_4 0 3785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S008.holds0_3 2449 1489 (by decide +kernel)) (Block.ok.part Edge16S110S008.holds0_4 0 3785 (by decide +kernel)))

theorem holds19_88 : Block.ok 16 data19_88 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S008.data0_2 958 2980) (Block.part Edge16S110S008.data0_3 0 2449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S008.holds0_2 958 2980 (by decide +kernel)) (Block.ok.part Edge16S110S008.holds0_3 0 2449 (by decide +kernel)))

theorem holds19_87 : Block.ok 16 data19_87 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S008.data0_0 3524 413) (Block.add Edge16S110S008.data0_1 (Block.part Edge16S110S008.data0_2 0 958)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S008.holds0_0 3524 413 (by decide +kernel)) (Block.ok.add Edge16S110S008.holds0_1 (Block.ok.part Edge16S110S008.holds0_2 0 958 (by decide +kernel))))

theorem holds19_86 : Block.ok 16 data19_86 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S007.data0_12 2138 1800) (Block.part Edge16S110S008.data0_0 0 3524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S007.holds0_12 2138 1800 (by decide +kernel)) (Block.ok.part Edge16S110S008.holds0_0 0 3524 (by decide +kernel)))

theorem holds19_85 : Block.ok 16 data19_85 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S007.data0_11 740 3198) (Block.part Edge16S110S007.data0_12 0 2138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S007.holds0_11 740 3198 (by decide +kernel)) (Block.ok.part Edge16S110S007.holds0_12 0 2138 (by decide +kernel)))

theorem holds19_84 : Block.ok 16 data19_84 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S007.data0_9 3242 696) (Block.add Edge16S110S007.data0_10 (Block.part Edge16S110S007.data0_11 0 740)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S007.holds0_9 3242 696 (by decide +kernel)) (Block.ok.add Edge16S110S007.holds0_10 (Block.ok.part Edge16S110S007.holds0_11 0 740 (by decide +kernel))))

theorem holds19_83 : Block.ok 16 data19_83 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S007.data0_8 1839 2099) (Block.part Edge16S110S007.data0_9 0 3242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S007.holds0_8 1839 2099 (by decide +kernel)) (Block.ok.part Edge16S110S007.holds0_9 0 3242 (by decide +kernel)))

theorem holds19_82 : Block.ok 16 data19_82 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S007.data0_7 425 3513) (Block.part Edge16S110S007.data0_8 0 1839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S007.holds0_7 425 3513 (by decide +kernel)) (Block.ok.part Edge16S110S007.holds0_8 0 1839 (by decide +kernel)))

theorem holds19_81 : Block.ok 16 data19_81 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S007.data0_5 2967 971) (Block.add Edge16S110S007.data0_6 (Block.part Edge16S110S007.data0_7 0 425)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S007.holds0_5 2967 971 (by decide +kernel)) (Block.ok.add Edge16S110S007.holds0_6 (Block.ok.part Edge16S110S007.holds0_7 0 425 (by decide +kernel))))

theorem holds19_80 : Block.ok 16 data19_80 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S007.data0_4 1664 2274) (Block.part Edge16S110S007.data0_5 0 2967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S007.holds0_4 1664 2274 (by decide +kernel)) (Block.ok.part Edge16S110S007.holds0_5 0 2967 (by decide +kernel)))

theorem holds19_79 : Block.ok 16 data19_79 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S007.data0_3 421 3517) (Block.part Edge16S110S007.data0_4 0 1664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S007.holds0_3 421 3517 (by decide +kernel)) (Block.ok.part Edge16S110S007.holds0_4 0 1664 (by decide +kernel)))

theorem holds19_78 : Block.ok 16 data19_78 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S007.data0_1 3131 807) (Block.add Edge16S110S007.data0_2 (Block.part Edge16S110S007.data0_3 0 421)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S007.holds0_1 3131 807 (by decide +kernel)) (Block.ok.add Edge16S110S007.holds0_2 (Block.ok.part Edge16S110S007.holds0_3 0 421 (by decide +kernel))))

theorem holds19_77 : Block.ok 16 data19_77 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S007.data0_0 1841 2096) (Block.part Edge16S110S007.data0_1 0 3131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S007.holds0_0 1841 2096 (by decide +kernel)) (Block.ok.part Edge16S110S007.holds0_1 0 3131 (by decide +kernel)))

theorem holds19_76 : Block.ok 16 data19_76 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S006.data0_12 643 3295) (Block.part Edge16S110S007.data0_0 0 1841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S006.holds0_12 643 3295 (by decide +kernel)) (Block.ok.part Edge16S110S007.holds0_0 0 1841 (by decide +kernel)))

theorem holds19_75 : Block.ok 16 data19_75 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S006.data0_10 3304 634) (Block.add Edge16S110S006.data0_11 (Block.part Edge16S110S006.data0_12 0 643)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S006.holds0_10 3304 634 (by decide +kernel)) (Block.ok.add Edge16S110S006.holds0_11 (Block.ok.part Edge16S110S006.holds0_12 0 643 (by decide +kernel))))

theorem holds19_74 : Block.ok 16 data19_74 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S006.data0_9 2151 1787) (Block.part Edge16S110S006.data0_10 0 3304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S006.holds0_9 2151 1787 (by decide +kernel)) (Block.ok.part Edge16S110S006.holds0_10 0 3304 (by decide +kernel)))

theorem holds19_73 : Block.ok 16 data19_73 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S006.data0_8 924 3014) (Block.part Edge16S110S006.data0_9 0 2151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S006.holds0_8 924 3014 (by decide +kernel)) (Block.ok.part Edge16S110S006.holds0_9 0 2151 (by decide +kernel)))

theorem holds19_72 : Block.ok 16 data19_72 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S006.data0_6 3728 209) (Block.add Edge16S110S006.data0_7 (Block.part Edge16S110S006.data0_8 0 924)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S006.holds0_6 3728 209 (by decide +kernel)) (Block.ok.add Edge16S110S006.holds0_7 (Block.ok.part Edge16S110S006.holds0_8 0 924 (by decide +kernel))))

theorem holds19_71 : Block.ok 16 data19_71 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S006.data0_5 2458 1480) (Block.part Edge16S110S006.data0_6 0 3728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S006.holds0_5 2458 1480 (by decide +kernel)) (Block.ok.part Edge16S110S006.holds0_6 0 3728 (by decide +kernel)))
