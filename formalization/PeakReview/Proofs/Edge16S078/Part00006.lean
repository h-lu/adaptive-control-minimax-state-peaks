module

public import PeakReview.Proofs.Edge16S078S000.Part00008
public import PeakReview.Proofs.Edge16S078S001.Part00009
public import PeakReview.Proofs.Edge16S078S002.Part00012
public import PeakReview.Proofs.Edge16S078S003.Part00010
public import PeakReview.Proofs.Edge16S078S004.Part00012
public import PeakReview.Proofs.Edge16S078S005.Part00014
public import PeakReview.Proofs.Edge16S078S006.Part00017
public import PeakReview.Proofs.Edge16S078S007.Part00019
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S078.Data

/-! Terminal root 16. The kernel checks every transition on 168,953 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds20_102 : Block.ok 16 data20_102 :=
  Block.pass (b := (Block.part Edge16S078S007.data0_12 111 3667)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S078S007.holds0_12 111 3667 (by decide +kernel))

theorem holds20_101 : Block.ok 16 data20_101 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S007.data0_11 152 3626) (Block.part Edge16S078S007.data0_12 0 111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S007.holds0_11 152 3626 (by decide +kernel)) (Block.ok.part Edge16S078S007.holds0_12 0 111 (by decide +kernel)))

theorem holds20_100 : Block.ok 16 data20_100 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S007.data0_10 3 3774) (Block.part Edge16S078S007.data0_11 0 152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S007.holds0_10 3 3774 (by decide +kernel)) (Block.ok.part Edge16S078S007.holds0_11 0 152 (by decide +kernel)))

theorem holds20_99 : Block.ok 16 data20_99 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S007.data0_8 3623 154) (Block.add Edge16S078S007.data0_9 (Block.part Edge16S078S007.data0_10 0 3)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S007.holds0_8 3623 154 (by decide +kernel)) (Block.ok.add Edge16S078S007.holds0_9 (Block.ok.part Edge16S078S007.holds0_10 0 3 (by decide +kernel))))

theorem holds20_98 : Block.ok 16 data20_98 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S007.data0_7 3455 323) (Block.part Edge16S078S007.data0_8 0 3623))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S007.holds0_7 3455 323 (by decide +kernel)) (Block.ok.part Edge16S078S007.holds0_8 0 3623 (by decide +kernel)))

theorem holds20_97 : Block.ok 16 data20_97 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S007.data0_6 3448 329) (Block.part Edge16S078S007.data0_7 0 3455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S007.holds0_6 3448 329 (by decide +kernel)) (Block.ok.part Edge16S078S007.holds0_7 0 3455 (by decide +kernel)))

theorem holds20_96 : Block.ok 16 data20_96 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S007.data0_5 3341 437) (Block.part Edge16S078S007.data0_6 0 3448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S007.holds0_5 3341 437 (by decide +kernel)) (Block.ok.part Edge16S078S007.holds0_6 0 3448 (by decide +kernel)))

theorem holds20_95 : Block.ok 16 data20_95 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S007.data0_4 3119 658) (Block.part Edge16S078S007.data0_5 0 3341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S007.holds0_4 3119 658 (by decide +kernel)) (Block.ok.part Edge16S078S007.holds0_5 0 3341 (by decide +kernel)))

theorem holds20_94 : Block.ok 16 data20_94 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S007.data0_3 2741 1037) (Block.part Edge16S078S007.data0_4 0 3119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S007.holds0_3 2741 1037 (by decide +kernel)) (Block.ok.part Edge16S078S007.holds0_4 0 3119 (by decide +kernel)))

theorem holds20_93 : Block.ok 16 data20_93 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S007.data0_2 2567 1210) (Block.part Edge16S078S007.data0_3 0 2741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S007.holds0_2 2567 1210 (by decide +kernel)) (Block.ok.part Edge16S078S007.holds0_3 0 2741 (by decide +kernel)))

theorem holds20_92 : Block.ok 16 data20_92 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S007.data0_1 2321 1457) (Block.part Edge16S078S007.data0_2 0 2567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S007.holds0_1 2321 1457 (by decide +kernel)) (Block.ok.part Edge16S078S007.holds0_2 0 2567 (by decide +kernel)))

theorem holds20_91 : Block.ok 16 data20_91 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S007.data0_0 1832 1945) (Block.part Edge16S078S007.data0_1 0 2321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S007.holds0_0 1832 1945 (by decide +kernel)) (Block.ok.part Edge16S078S007.holds0_1 0 2321 (by decide +kernel)))

theorem holds20_90 : Block.ok 16 data20_90 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S006.data0_12 1504 2274) (Block.part Edge16S078S007.data0_0 0 1832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S006.holds0_12 1504 2274 (by decide +kernel)) (Block.ok.part Edge16S078S007.holds0_0 0 1832 (by decide +kernel)))

theorem holds20_89 : Block.ok 16 data20_89 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S006.data0_11 1193 2585) (Block.part Edge16S078S006.data0_12 0 1504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S006.holds0_11 1193 2585 (by decide +kernel)) (Block.ok.part Edge16S078S006.holds0_12 0 1504 (by decide +kernel)))

theorem holds20_88 : Block.ok 16 data20_88 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S006.data0_10 1108 2669) (Block.part Edge16S078S006.data0_11 0 1193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S006.holds0_10 1108 2669 (by decide +kernel)) (Block.ok.part Edge16S078S006.holds0_11 0 1193 (by decide +kernel)))

theorem holds20_87 : Block.ok 16 data20_87 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S006.data0_9 1069 2709) (Block.part Edge16S078S006.data0_10 0 1108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S006.holds0_9 1069 2709 (by decide +kernel)) (Block.ok.part Edge16S078S006.holds0_10 0 1108 (by decide +kernel)))

theorem holds20_86 : Block.ok 16 data20_86 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S006.data0_8 1052 2725) (Block.part Edge16S078S006.data0_9 0 1069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S006.holds0_8 1052 2725 (by decide +kernel)) (Block.ok.part Edge16S078S006.holds0_9 0 1069 (by decide +kernel)))

theorem holds20_85 : Block.ok 16 data20_85 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S006.data0_7 930 2848) (Block.part Edge16S078S006.data0_8 0 1052))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S006.holds0_7 930 2848 (by decide +kernel)) (Block.ok.part Edge16S078S006.holds0_8 0 1052 (by decide +kernel)))

theorem holds20_84 : Block.ok 16 data20_84 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S006.data0_6 698 3079) (Block.part Edge16S078S006.data0_7 0 930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S006.holds0_6 698 3079 (by decide +kernel)) (Block.ok.part Edge16S078S006.holds0_7 0 930 (by decide +kernel)))

theorem holds20_83 : Block.ok 16 data20_83 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S006.data0_5 441 3337) (Block.part Edge16S078S006.data0_6 0 698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S006.holds0_5 441 3337 (by decide +kernel)) (Block.ok.part Edge16S078S006.holds0_6 0 698 (by decide +kernel)))

theorem holds20_82 : Block.ok 16 data20_82 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S006.data0_4 246 3531) (Block.part Edge16S078S006.data0_5 0 441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S006.holds0_4 246 3531 (by decide +kernel)) (Block.ok.part Edge16S078S006.holds0_5 0 441 (by decide +kernel)))

theorem holds20_81 : Block.ok 16 data20_81 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S006.data0_3 333 3445) (Block.part Edge16S078S006.data0_4 0 246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S006.holds0_3 333 3445 (by decide +kernel)) (Block.ok.part Edge16S078S006.holds0_4 0 246 (by decide +kernel)))

theorem holds20_80 : Block.ok 16 data20_80 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S006.data0_2 406 3371) (Block.part Edge16S078S006.data0_3 0 333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S006.holds0_2 406 3371 (by decide +kernel)) (Block.ok.part Edge16S078S006.holds0_3 0 333 (by decide +kernel)))

theorem holds20_79 : Block.ok 16 data20_79 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S006.data0_1 345 3433) (Block.part Edge16S078S006.data0_2 0 406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S006.holds0_1 345 3433 (by decide +kernel)) (Block.ok.part Edge16S078S006.holds0_2 0 406 (by decide +kernel)))

theorem holds20_78 : Block.ok 16 data20_78 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S006.data0_0 230 3547) (Block.part Edge16S078S006.data0_1 0 345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S006.holds0_0 230 3547 (by decide +kernel)) (Block.ok.part Edge16S078S006.holds0_1 0 345 (by decide +kernel)))

theorem holds20_77 : Block.ok 16 data20_77 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S005.data0_12 131 3647) (Block.part Edge16S078S006.data0_0 0 230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S005.holds0_12 131 3647 (by decide +kernel)) (Block.ok.part Edge16S078S006.holds0_0 0 230 (by decide +kernel)))

theorem holds20_76 : Block.ok 16 data20_76 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S005.data0_10 3637 140) (Block.add Edge16S078S005.data0_11 (Block.part Edge16S078S005.data0_12 0 131)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S005.holds0_10 3637 140 (by decide +kernel)) (Block.ok.add Edge16S078S005.holds0_11 (Block.ok.part Edge16S078S005.holds0_12 0 131 (by decide +kernel))))

theorem holds20_75 : Block.ok 16 data20_75 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S005.data0_9 3648 130) (Block.part Edge16S078S005.data0_10 0 3637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S005.holds0_9 3648 130 (by decide +kernel)) (Block.ok.part Edge16S078S005.holds0_10 0 3637 (by decide +kernel)))

theorem holds20_74 : Block.ok 16 data20_74 :=
  Block.pass (b := (Block.part Edge16S078S005.data0_9 12 3636)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S078S005.holds0_9 12 3636 (by decide +kernel))

theorem holds20_73 : Block.ok 16 data20_73 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S005.data0_7 3690 88) (Block.add Edge16S078S005.data0_8 (Block.part Edge16S078S005.data0_9 0 12)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S005.holds0_7 3690 88 (by decide +kernel)) (Block.ok.add Edge16S078S005.holds0_8 (Block.ok.part Edge16S078S005.holds0_9 0 12 (by decide +kernel))))

theorem holds20_72 : Block.ok 16 data20_72 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S005.data0_6 3498 279) (Block.part Edge16S078S005.data0_7 0 3690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S005.holds0_6 3498 279 (by decide +kernel)) (Block.ok.part Edge16S078S005.holds0_7 0 3690 (by decide +kernel)))

theorem holds20_71 : Block.ok 16 data20_71 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S005.data0_5 3293 485) (Block.part Edge16S078S005.data0_6 0 3498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S005.holds0_5 3293 485 (by decide +kernel)) (Block.ok.part Edge16S078S005.holds0_6 0 3498 (by decide +kernel)))

theorem holds20_70 : Block.ok 16 data20_70 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S005.data0_4 3372 405) (Block.part Edge16S078S005.data0_5 0 3293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S005.holds0_4 3372 405 (by decide +kernel)) (Block.ok.part Edge16S078S005.holds0_5 0 3293 (by decide +kernel)))

theorem holds20_69 : Block.ok 16 data20_69 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S005.data0_3 3569 209) (Block.part Edge16S078S005.data0_4 0 3372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S005.holds0_3 3569 209 (by decide +kernel)) (Block.ok.part Edge16S078S005.holds0_4 0 3372 (by decide +kernel)))

theorem holds20_68 : Block.ok 16 data20_68 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S005.data0_2 3679 98) (Block.part Edge16S078S005.data0_3 0 3569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S005.holds0_2 3679 98 (by decide +kernel)) (Block.ok.part Edge16S078S005.holds0_3 0 3569 (by decide +kernel)))

theorem holds20_67 : Block.ok 16 data20_67 :=
  Block.pass (b := (Block.part Edge16S078S005.data0_2 66 3613)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S078S005.holds0_2 66 3613 (by decide +kernel))

theorem holds20_66 : Block.ok 16 data20_66 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S005.data0_1 208 3570) (Block.part Edge16S078S005.data0_2 0 66))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S005.holds0_1 208 3570 (by decide +kernel)) (Block.ok.part Edge16S078S005.holds0_2 0 66 (by decide +kernel)))

theorem holds20_65 : Block.ok 16 data20_65 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S005.data0_0 350 3427) (Block.part Edge16S078S005.data0_1 0 208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S005.holds0_0 350 3427 (by decide +kernel)) (Block.ok.part Edge16S078S005.holds0_1 0 208 (by decide +kernel)))

theorem holds20_64 : Block.ok 16 data20_64 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S004.data0_12 438 3340) (Block.part Edge16S078S005.data0_0 0 350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S004.holds0_12 438 3340 (by decide +kernel)) (Block.ok.part Edge16S078S005.holds0_0 0 350 (by decide +kernel)))

theorem holds20_63 : Block.ok 16 data20_63 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S004.data0_11 392 3386) (Block.part Edge16S078S004.data0_12 0 438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S004.holds0_11 392 3386 (by decide +kernel)) (Block.ok.part Edge16S078S004.holds0_12 0 438 (by decide +kernel)))

theorem holds20_62 : Block.ok 16 data20_62 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S004.data0_10 285 3492) (Block.part Edge16S078S004.data0_11 0 392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S004.holds0_10 285 3492 (by decide +kernel)) (Block.ok.part Edge16S078S004.holds0_11 0 392 (by decide +kernel)))

theorem holds20_61 : Block.ok 16 data20_61 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S004.data0_9 272 3506) (Block.part Edge16S078S004.data0_10 0 285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S004.holds0_9 272 3506 (by decide +kernel)) (Block.ok.part Edge16S078S004.holds0_10 0 285 (by decide +kernel)))
