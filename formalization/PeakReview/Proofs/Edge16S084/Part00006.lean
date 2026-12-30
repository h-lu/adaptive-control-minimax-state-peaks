module

public import PeakReview.Proofs.Edge16S084S000.Part00014
public import PeakReview.Proofs.Edge16S084S001.Part00018
public import PeakReview.Proofs.Edge16S084S002.Part00018
public import PeakReview.Proofs.Edge16S084S003.Part00022
public import PeakReview.Proofs.Edge16S084S004.Part00021
public import PeakReview.Proofs.Edge16S084S005.Part00020
public import PeakReview.Proofs.Edge16S084S006.Part00022
public import PeakReview.Proofs.Edge16S084S007.Part00023
public import PeakReview.Proofs.Edge16S084S008.Part00022
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S084.Data

/-! Terminal root 16. The kernel checks every transition on 168,587 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds21_112 : Block.ok 16 data21_112 :=
  Block.pass (b := (Block.part Edge16S084S008.data0_12 180 3649)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S084S008.holds0_12 180 3649 (by decide +kernel))

theorem holds21_111 : Block.ok 16 data21_111 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S008.data0_11 223 3605) (Block.part Edge16S084S008.data0_12 0 180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S008.holds0_11 223 3605 (by decide +kernel)) (Block.ok.part Edge16S084S008.holds0_12 0 180 (by decide +kernel)))

theorem holds21_110 : Block.ok 16 data21_110 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S008.data0_10 157 3671) (Block.part Edge16S084S008.data0_11 0 223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S008.holds0_10 157 3671 (by decide +kernel)) (Block.ok.part Edge16S084S008.holds0_11 0 223 (by decide +kernel)))

theorem holds21_109 : Block.ok 16 data21_109 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S008.data0_9 204 3624) (Block.part Edge16S084S008.data0_10 0 157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S008.holds0_9 204 3624 (by decide +kernel)) (Block.ok.part Edge16S084S008.holds0_10 0 157 (by decide +kernel)))

theorem holds21_108 : Block.ok 16 data21_108 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S008.data0_8 202 3626) (Block.part Edge16S084S008.data0_9 0 204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S008.holds0_8 202 3626 (by decide +kernel)) (Block.ok.part Edge16S084S008.holds0_9 0 204 (by decide +kernel)))

theorem holds21_107 : Block.ok 16 data21_107 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S008.data0_7 76 3752) (Block.part Edge16S084S008.data0_8 0 202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S008.holds0_7 76 3752 (by decide +kernel)) (Block.ok.part Edge16S084S008.holds0_8 0 202 (by decide +kernel)))

theorem holds21_106 : Block.ok 16 data21_106 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S008.data0_5 3781 47) (Block.add Edge16S084S008.data0_6 (Block.part Edge16S084S008.data0_7 0 76)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S008.holds0_5 3781 47 (by decide +kernel)) (Block.ok.add Edge16S084S008.holds0_6 (Block.ok.part Edge16S084S008.holds0_7 0 76 (by decide +kernel))))

theorem holds21_105 : Block.ok 16 data21_105 :=
  Block.pass (b := (Block.part Edge16S084S008.data0_5 36 3745)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S084S008.holds0_5 36 3745 (by decide +kernel))

theorem holds21_104 : Block.ok 16 data21_104 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S008.data0_4 135 3693) (Block.part Edge16S084S008.data0_5 0 36))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S008.holds0_4 135 3693 (by decide +kernel)) (Block.ok.part Edge16S084S008.holds0_5 0 36 (by decide +kernel)))

theorem holds21_103 : Block.ok 16 data21_103 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S008.data0_3 236 3592) (Block.part Edge16S084S008.data0_4 0 135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S008.holds0_3 236 3592 (by decide +kernel)) (Block.ok.part Edge16S084S008.holds0_4 0 135 (by decide +kernel)))

theorem holds21_102 : Block.ok 16 data21_102 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S008.data0_2 362 3466) (Block.part Edge16S084S008.data0_3 0 236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S008.holds0_2 362 3466 (by decide +kernel)) (Block.ok.part Edge16S084S008.holds0_3 0 236 (by decide +kernel)))

theorem holds21_101 : Block.ok 16 data21_101 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S008.data0_1 462 3366) (Block.part Edge16S084S008.data0_2 0 362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S008.holds0_1 462 3366 (by decide +kernel)) (Block.ok.part Edge16S084S008.holds0_2 0 362 (by decide +kernel)))

theorem holds21_100 : Block.ok 16 data21_100 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S008.data0_0 489 3339) (Block.part Edge16S084S008.data0_1 0 462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S008.holds0_0 489 3339 (by decide +kernel)) (Block.ok.part Edge16S084S008.holds0_1 0 462 (by decide +kernel)))

theorem holds21_99 : Block.ok 16 data21_99 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S007.data0_12 371 3458) (Block.part Edge16S084S008.data0_0 0 489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S007.holds0_12 371 3458 (by decide +kernel)) (Block.ok.part Edge16S084S008.holds0_0 0 489 (by decide +kernel)))

theorem holds21_98 : Block.ok 16 data21_98 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S007.data0_11 238 3590) (Block.part Edge16S084S007.data0_12 0 371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S007.holds0_11 238 3590 (by decide +kernel)) (Block.ok.part Edge16S084S007.holds0_12 0 371 (by decide +kernel)))

theorem holds21_97 : Block.ok 16 data21_97 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S007.data0_10 90 3738) (Block.part Edge16S084S007.data0_11 0 238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S007.holds0_10 90 3738 (by decide +kernel)) (Block.ok.part Edge16S084S007.holds0_11 0 238 (by decide +kernel)))

theorem holds21_96 : Block.ok 16 data21_96 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S007.data0_8 3707 121) (Block.add Edge16S084S007.data0_9 (Block.part Edge16S084S007.data0_10 0 90)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S007.holds0_8 3707 121 (by decide +kernel)) (Block.ok.add Edge16S084S007.holds0_9 (Block.ok.part Edge16S084S007.holds0_10 0 90 (by decide +kernel))))

theorem holds21_95 : Block.ok 16 data21_95 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S007.data0_7 3555 273) (Block.part Edge16S084S007.data0_8 0 3707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S007.holds0_7 3555 273 (by decide +kernel)) (Block.ok.part Edge16S084S007.holds0_8 0 3707 (by decide +kernel)))

theorem holds21_94 : Block.ok 16 data21_94 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S007.data0_6 3278 550) (Block.part Edge16S084S007.data0_7 0 3555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S007.holds0_6 3278 550 (by decide +kernel)) (Block.ok.part Edge16S084S007.holds0_7 0 3555 (by decide +kernel)))

theorem holds21_93 : Block.ok 16 data21_93 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S007.data0_5 2988 840) (Block.part Edge16S084S007.data0_6 0 3278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S007.holds0_5 2988 840 (by decide +kernel)) (Block.ok.part Edge16S084S007.holds0_6 0 3278 (by decide +kernel)))

theorem holds21_92 : Block.ok 16 data21_92 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S007.data0_4 2844 984) (Block.part Edge16S084S007.data0_5 0 2988))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S007.holds0_4 2844 984 (by decide +kernel)) (Block.ok.part Edge16S084S007.holds0_5 0 2988 (by decide +kernel)))

theorem holds21_91 : Block.ok 16 data21_91 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S007.data0_3 2617 1211) (Block.part Edge16S084S007.data0_4 0 2844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S007.holds0_3 2617 1211 (by decide +kernel)) (Block.ok.part Edge16S084S007.holds0_4 0 2844 (by decide +kernel)))

theorem holds21_90 : Block.ok 16 data21_90 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S007.data0_2 2505 1323) (Block.part Edge16S084S007.data0_3 0 2617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S007.holds0_2 2505 1323 (by decide +kernel)) (Block.ok.part Edge16S084S007.holds0_3 0 2617 (by decide +kernel)))

theorem holds21_89 : Block.ok 16 data21_89 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S007.data0_1 2390 1438) (Block.part Edge16S084S007.data0_2 0 2505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S007.holds0_1 2390 1438 (by decide +kernel)) (Block.ok.part Edge16S084S007.holds0_2 0 2505 (by decide +kernel)))

theorem holds21_88 : Block.ok 16 data21_88 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S007.data0_0 2308 1520) (Block.part Edge16S084S007.data0_1 0 2390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S007.holds0_0 2308 1520 (by decide +kernel)) (Block.ok.part Edge16S084S007.holds0_1 0 2390 (by decide +kernel)))

theorem holds21_87 : Block.ok 16 data21_87 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S006.data0_12 2281 1548) (Block.part Edge16S084S007.data0_0 0 2308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S006.holds0_12 2281 1548 (by decide +kernel)) (Block.ok.part Edge16S084S007.holds0_0 0 2308 (by decide +kernel)))

theorem holds21_86 : Block.ok 16 data21_86 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S006.data0_11 2212 1616) (Block.part Edge16S084S006.data0_12 0 2281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S006.holds0_11 2212 1616 (by decide +kernel)) (Block.ok.part Edge16S084S006.holds0_12 0 2281 (by decide +kernel)))

theorem holds21_85 : Block.ok 16 data21_85 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S006.data0_10 2025 1803) (Block.part Edge16S084S006.data0_11 0 2212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S006.holds0_10 2025 1803 (by decide +kernel)) (Block.ok.part Edge16S084S006.holds0_11 0 2212 (by decide +kernel)))

theorem holds21_84 : Block.ok 16 data21_84 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S006.data0_9 1670 2158) (Block.part Edge16S084S006.data0_10 0 2025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S006.holds0_9 1670 2158 (by decide +kernel)) (Block.ok.part Edge16S084S006.holds0_10 0 2025 (by decide +kernel)))

theorem holds21_83 : Block.ok 16 data21_83 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S006.data0_8 1351 2477) (Block.part Edge16S084S006.data0_9 0 1670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S006.holds0_8 1351 2477 (by decide +kernel)) (Block.ok.part Edge16S084S006.holds0_9 0 1670 (by decide +kernel)))

theorem holds21_82 : Block.ok 16 data21_82 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S006.data0_7 1117 2711) (Block.part Edge16S084S006.data0_8 0 1351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S006.holds0_7 1117 2711 (by decide +kernel)) (Block.ok.part Edge16S084S006.holds0_8 0 1351 (by decide +kernel)))

theorem holds21_81 : Block.ok 16 data21_81 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S006.data0_6 726 3103) (Block.part Edge16S084S006.data0_7 0 1117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S006.holds0_6 726 3103 (by decide +kernel)) (Block.ok.part Edge16S084S006.holds0_7 0 1117 (by decide +kernel)))

theorem holds21_80 : Block.ok 16 data21_80 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S006.data0_5 386 3442) (Block.part Edge16S084S006.data0_6 0 726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S006.holds0_5 386 3442 (by decide +kernel)) (Block.ok.part Edge16S084S006.holds0_6 0 726 (by decide +kernel)))

theorem holds21_79 : Block.ok 16 data21_79 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S006.data0_4 129 3699) (Block.part Edge16S084S006.data0_5 0 386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S006.holds0_4 129 3699 (by decide +kernel)) (Block.ok.part Edge16S084S006.holds0_5 0 386 (by decide +kernel)))

theorem holds21_78 : Block.ok 16 data21_78 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S006.data0_2 3670 158) (Block.add Edge16S084S006.data0_3 (Block.part Edge16S084S006.data0_4 0 129)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S006.holds0_2 3670 158 (by decide +kernel)) (Block.ok.add Edge16S084S006.holds0_3 (Block.ok.part Edge16S084S006.holds0_4 0 129 (by decide +kernel))))

theorem holds21_77 : Block.ok 16 data21_77 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S006.data0_1 3415 413) (Block.part Edge16S084S006.data0_2 0 3670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S006.holds0_1 3415 413 (by decide +kernel)) (Block.ok.part Edge16S084S006.holds0_2 0 3670 (by decide +kernel)))

theorem holds21_76 : Block.ok 16 data21_76 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S006.data0_0 3258 570) (Block.part Edge16S084S006.data0_1 0 3415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S006.holds0_0 3258 570 (by decide +kernel)) (Block.ok.part Edge16S084S006.holds0_1 0 3415 (by decide +kernel)))

theorem holds21_75 : Block.ok 16 data21_75 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S005.data0_12 2967 862) (Block.part Edge16S084S006.data0_0 0 3258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S005.holds0_12 2967 862 (by decide +kernel)) (Block.ok.part Edge16S084S006.holds0_0 0 3258 (by decide +kernel)))

theorem holds21_74 : Block.ok 16 data21_74 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S005.data0_11 2692 1136) (Block.part Edge16S084S005.data0_12 0 2967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S005.holds0_11 2692 1136 (by decide +kernel)) (Block.ok.part Edge16S084S005.holds0_12 0 2967 (by decide +kernel)))

theorem holds21_73 : Block.ok 16 data21_73 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S005.data0_10 2384 1444) (Block.part Edge16S084S005.data0_11 0 2692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S005.holds0_10 2384 1444 (by decide +kernel)) (Block.ok.part Edge16S084S005.holds0_11 0 2692 (by decide +kernel)))

theorem holds21_72 : Block.ok 16 data21_72 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S005.data0_9 2022 1806) (Block.part Edge16S084S005.data0_10 0 2384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S005.holds0_9 2022 1806 (by decide +kernel)) (Block.ok.part Edge16S084S005.holds0_10 0 2384 (by decide +kernel)))

theorem holds21_71 : Block.ok 16 data21_71 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S005.data0_8 1612 2216) (Block.part Edge16S084S005.data0_9 0 2022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S005.holds0_8 1612 2216 (by decide +kernel)) (Block.ok.part Edge16S084S005.holds0_9 0 2022 (by decide +kernel)))
