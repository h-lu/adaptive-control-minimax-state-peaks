module

public import PeakReview.Proofs.Edge16S104.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,701 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_105 : Block.ok 16 data19_105 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S010.data0_5 700 3041) (Block.part Edge16S104S010.data0_6 0 2441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S010.holds0_5 700 3041 (by decide +kernel)) (Block.ok.part Edge16S104S010.holds0_6 0 2441 (by decide +kernel)))

theorem holds19_104 : Block.ok 16 data19_104 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S010.data0_3 2751 990) (Block.add Edge16S104S010.data0_4 (Block.part Edge16S104S010.data0_5 0 700)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S010.holds0_3 2751 990 (by decide +kernel)) (Block.ok.add Edge16S104S010.holds0_4 (Block.ok.part Edge16S104S010.holds0_5 0 700 (by decide +kernel))))

theorem holds19_103 : Block.ok 16 data19_103 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S010.data0_2 1125 2616) (Block.part Edge16S104S010.data0_3 0 2751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S010.holds0_2 1125 2616 (by decide +kernel)) (Block.ok.part Edge16S104S010.holds0_3 0 2751 (by decide +kernel)))

theorem holds19_102 : Block.ok 16 data19_102 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S010.data0_0 3322 419) (Block.add Edge16S104S010.data0_1 (Block.part Edge16S104S010.data0_2 0 1125)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S010.holds0_0 3322 419 (by decide +kernel)) (Block.ok.add Edge16S104S010.holds0_1 (Block.ok.part Edge16S104S010.holds0_2 0 1125 (by decide +kernel))))

theorem holds19_101 : Block.ok 16 data19_101 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S009.data0_12 1865 1877) (Block.part Edge16S104S010.data0_0 0 3322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S009.holds0_12 1865 1877 (by decide +kernel)) (Block.ok.part Edge16S104S010.holds0_0 0 3322 (by decide +kernel)))

theorem holds19_100 : Block.ok 16 data19_100 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S009.data0_11 315 3426) (Block.part Edge16S104S009.data0_12 0 1865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S009.holds0_11 315 3426 (by decide +kernel)) (Block.ok.part Edge16S104S009.holds0_12 0 1865 (by decide +kernel)))

theorem holds19_99 : Block.ok 16 data19_99 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S009.data0_9 2411 1330) (Block.add Edge16S104S009.data0_10 (Block.part Edge16S104S009.data0_11 0 315)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S009.holds0_9 2411 1330 (by decide +kernel)) (Block.ok.add Edge16S104S009.holds0_10 (Block.ok.part Edge16S104S009.holds0_11 0 315 (by decide +kernel))))

theorem holds19_98 : Block.ok 16 data19_98 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S009.data0_8 808 2934) (Block.part Edge16S104S009.data0_9 0 2411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S009.holds0_8 808 2934 (by decide +kernel)) (Block.ok.part Edge16S104S009.holds0_9 0 2411 (by decide +kernel)))

theorem holds19_97 : Block.ok 16 data19_97 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S009.data0_6 3173 568) (Block.add Edge16S104S009.data0_7 (Block.part Edge16S104S009.data0_8 0 808)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S009.holds0_6 3173 568 (by decide +kernel)) (Block.ok.add Edge16S104S009.holds0_7 (Block.ok.part Edge16S104S009.holds0_8 0 808 (by decide +kernel))))

theorem holds19_96 : Block.ok 16 data19_96 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S009.data0_5 1819 1922) (Block.part Edge16S104S009.data0_6 0 3173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S009.holds0_5 1819 1922 (by decide +kernel)) (Block.ok.part Edge16S104S009.holds0_6 0 3173 (by decide +kernel)))

theorem holds19_95 : Block.ok 16 data19_95 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S009.data0_4 400 3342) (Block.part Edge16S104S009.data0_5 0 1819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S009.holds0_4 400 3342 (by decide +kernel)) (Block.ok.part Edge16S104S009.holds0_5 0 1819 (by decide +kernel)))

theorem holds19_94 : Block.ok 16 data19_94 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S009.data0_2 2612 1129) (Block.add Edge16S104S009.data0_3 (Block.part Edge16S104S009.data0_4 0 400)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S009.holds0_2 2612 1129 (by decide +kernel)) (Block.ok.add Edge16S104S009.holds0_3 (Block.ok.part Edge16S104S009.holds0_4 0 400 (by decide +kernel))))

theorem holds19_93 : Block.ok 16 data19_93 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S009.data0_1 1225 2516) (Block.part Edge16S104S009.data0_2 0 2612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S009.holds0_1 1225 2516 (by decide +kernel)) (Block.ok.part Edge16S104S009.holds0_2 0 2612 (by decide +kernel)))

theorem holds19_92 : Block.ok 16 data19_92 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S008.data0_12 3658 84) (Block.add Edge16S104S009.data0_0 (Block.part Edge16S104S009.data0_1 0 1225)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S008.holds0_12 3658 84 (by decide +kernel)) (Block.ok.add Edge16S104S009.holds0_0 (Block.ok.part Edge16S104S009.holds0_1 0 1225 (by decide +kernel))))

theorem holds19_91 : Block.ok 16 data19_91 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S008.data0_11 2217 1524) (Block.part Edge16S104S008.data0_12 0 3658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S008.holds0_11 2217 1524 (by decide +kernel)) (Block.ok.part Edge16S104S008.holds0_12 0 3658 (by decide +kernel)))

theorem holds19_90 : Block.ok 16 data19_90 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S008.data0_10 752 2989) (Block.part Edge16S104S008.data0_11 0 2217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S008.holds0_10 752 2989 (by decide +kernel)) (Block.ok.part Edge16S104S008.holds0_11 0 2217 (by decide +kernel)))

theorem holds19_89 : Block.ok 16 data19_89 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S008.data0_8 3014 728) (Block.add Edge16S104S008.data0_9 (Block.part Edge16S104S008.data0_10 0 752)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S008.holds0_8 3014 728 (by decide +kernel)) (Block.ok.add Edge16S104S008.holds0_9 (Block.ok.part Edge16S104S008.holds0_10 0 752 (by decide +kernel))))

theorem holds19_88 : Block.ok 16 data19_88 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S008.data0_7 1545 2196) (Block.part Edge16S104S008.data0_8 0 3014))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S008.holds0_7 1545 2196 (by decide +kernel)) (Block.ok.part Edge16S104S008.holds0_8 0 3014 (by decide +kernel)))

theorem holds19_87 : Block.ok 16 data19_87 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S008.data0_6 64 3677) (Block.part Edge16S104S008.data0_7 0 1545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S008.holds0_6 64 3677 (by decide +kernel)) (Block.ok.part Edge16S104S008.holds0_7 0 1545 (by decide +kernel)))

theorem holds19_86 : Block.ok 16 data19_86 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S008.data0_4 2207 1535) (Block.add Edge16S104S008.data0_5 (Block.part Edge16S104S008.data0_6 0 64)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S008.holds0_4 2207 1535 (by decide +kernel)) (Block.ok.add Edge16S104S008.holds0_5 (Block.ok.part Edge16S104S008.holds0_6 0 64 (by decide +kernel))))

theorem holds19_85 : Block.ok 16 data19_85 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S008.data0_3 638 3103) (Block.part Edge16S104S008.data0_4 0 2207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S008.holds0_3 638 3103 (by decide +kernel)) (Block.ok.part Edge16S104S008.holds0_4 0 2207 (by decide +kernel)))

theorem holds19_84 : Block.ok 16 data19_84 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S008.data0_1 2819 922) (Block.add Edge16S104S008.data0_2 (Block.part Edge16S104S008.data0_3 0 638)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S008.holds0_1 2819 922 (by decide +kernel)) (Block.ok.add Edge16S104S008.holds0_2 (Block.ok.part Edge16S104S008.holds0_3 0 638 (by decide +kernel))))

theorem holds19_83 : Block.ok 16 data19_83 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S008.data0_0 1292 2449) (Block.part Edge16S104S008.data0_1 0 2819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S008.holds0_0 1292 2449 (by decide +kernel)) (Block.ok.part Edge16S104S008.holds0_1 0 2819 (by decide +kernel)))

theorem holds19_82 : Block.ok 16 data19_82 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S007.data0_11 3709 32) (Block.add Edge16S104S007.data0_12 (Block.part Edge16S104S008.data0_0 0 1292)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S007.holds0_11 3709 32 (by decide +kernel)) (Block.ok.add Edge16S104S007.holds0_12 (Block.ok.part Edge16S104S008.holds0_0 0 1292 (by decide +kernel))))

theorem holds19_81 : Block.ok 16 data19_81 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S007.data0_10 2307 1434) (Block.part Edge16S104S007.data0_11 0 3709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S007.holds0_10 2307 1434 (by decide +kernel)) (Block.ok.part Edge16S104S007.holds0_11 0 3709 (by decide +kernel)))

theorem holds19_80 : Block.ok 16 data19_80 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S007.data0_9 943 2798) (Block.part Edge16S104S007.data0_10 0 2307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S007.holds0_9 943 2798 (by decide +kernel)) (Block.ok.part Edge16S104S007.holds0_10 0 2307 (by decide +kernel)))

theorem holds19_79 : Block.ok 16 data19_79 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S007.data0_7 3231 510) (Block.add Edge16S104S007.data0_8 (Block.part Edge16S104S007.data0_9 0 943)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S007.holds0_7 3231 510 (by decide +kernel)) (Block.ok.add Edge16S104S007.holds0_8 (Block.ok.part Edge16S104S007.holds0_9 0 943 (by decide +kernel))))

theorem holds19_78 : Block.ok 16 data19_78 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S007.data0_6 1849 1892) (Block.part Edge16S104S007.data0_7 0 3231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S007.holds0_6 1849 1892 (by decide +kernel)) (Block.ok.part Edge16S104S007.holds0_7 0 3231 (by decide +kernel)))

theorem holds19_77 : Block.ok 16 data19_77 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S007.data0_5 365 3376) (Block.part Edge16S104S007.data0_6 0 1849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S007.holds0_5 365 3376 (by decide +kernel)) (Block.ok.part Edge16S104S007.holds0_6 0 1849 (by decide +kernel)))

theorem holds19_76 : Block.ok 16 data19_76 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S007.data0_3 2831 910) (Block.add Edge16S104S007.data0_4 (Block.part Edge16S104S007.data0_5 0 365)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S007.holds0_3 2831 910 (by decide +kernel)) (Block.ok.add Edge16S104S007.holds0_4 (Block.ok.part Edge16S104S007.holds0_5 0 365 (by decide +kernel))))

theorem holds19_75 : Block.ok 16 data19_75 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S007.data0_2 1408 2333) (Block.part Edge16S104S007.data0_3 0 2831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S007.holds0_2 1408 2333 (by decide +kernel)) (Block.ok.part Edge16S104S007.holds0_3 0 2831 (by decide +kernel)))

theorem holds19_74 : Block.ok 16 data19_74 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S007.data0_1 102 3639) (Block.part Edge16S104S007.data0_2 0 1408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S007.holds0_1 102 3639 (by decide +kernel)) (Block.ok.part Edge16S104S007.holds0_2 0 1408 (by decide +kernel)))

theorem holds19_73 : Block.ok 16 data19_73 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S006.data0_12 2515 1227) (Block.add Edge16S104S007.data0_0 (Block.part Edge16S104S007.data0_1 0 102)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S006.holds0_12 2515 1227 (by decide +kernel)) (Block.ok.add Edge16S104S007.holds0_0 (Block.ok.part Edge16S104S007.holds0_1 0 102 (by decide +kernel))))

theorem holds19_72 : Block.ok 16 data19_72 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S006.data0_11 1252 2489) (Block.part Edge16S104S006.data0_12 0 2515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S006.holds0_11 1252 2489 (by decide +kernel)) (Block.ok.part Edge16S104S006.holds0_12 0 2515 (by decide +kernel)))

theorem holds19_71 : Block.ok 16 data19_71 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S006.data0_10 2 3739) (Block.part Edge16S104S006.data0_11 0 1252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S006.holds0_10 2 3739 (by decide +kernel)) (Block.ok.part Edge16S104S006.holds0_11 0 1252 (by decide +kernel)))

theorem holds19_70 : Block.ok 16 data19_70 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S006.data0_8 2511 1231) (Block.add Edge16S104S006.data0_9 (Block.part Edge16S104S006.data0_10 0 2)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S006.holds0_8 2511 1231 (by decide +kernel)) (Block.ok.add Edge16S104S006.holds0_9 (Block.ok.part Edge16S104S006.holds0_10 0 2 (by decide +kernel))))

theorem holds19_69 : Block.ok 16 data19_69 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S006.data0_7 1250 2491) (Block.part Edge16S104S006.data0_8 0 2511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S006.holds0_7 1250 2491 (by decide +kernel)) (Block.ok.part Edge16S104S006.holds0_8 0 2511 (by decide +kernel)))

theorem holds19_68 : Block.ok 16 data19_68 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S006.data0_5 3538 203) (Block.add Edge16S104S006.data0_6 (Block.part Edge16S104S006.data0_7 0 1250)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S006.holds0_5 3538 203 (by decide +kernel)) (Block.ok.add Edge16S104S006.holds0_6 (Block.ok.part Edge16S104S006.holds0_7 0 1250 (by decide +kernel))))

theorem holds19_67 : Block.ok 16 data19_67 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S006.data0_4 2129 1613) (Block.part Edge16S104S006.data0_5 0 3538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S006.holds0_4 2129 1613 (by decide +kernel)) (Block.ok.part Edge16S104S006.holds0_5 0 3538 (by decide +kernel)))

theorem holds19_66 : Block.ok 16 data19_66 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S006.data0_3 685 3056) (Block.part Edge16S104S006.data0_4 0 2129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S006.holds0_3 685 3056 (by decide +kernel)) (Block.ok.part Edge16S104S006.holds0_4 0 2129 (by decide +kernel)))

theorem holds19_65 : Block.ok 16 data19_65 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S006.data0_1 2965 776) (Block.add Edge16S104S006.data0_2 (Block.part Edge16S104S006.data0_3 0 685)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S006.holds0_1 2965 776 (by decide +kernel)) (Block.ok.add Edge16S104S006.holds0_2 (Block.ok.part Edge16S104S006.holds0_3 0 685 (by decide +kernel))))

theorem holds19_64 : Block.ok 16 data19_64 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S006.data0_0 1547 2194) (Block.part Edge16S104S006.data0_1 0 2965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S006.holds0_0 1547 2194 (by decide +kernel)) (Block.ok.part Edge16S104S006.holds0_1 0 2965 (by decide +kernel)))
