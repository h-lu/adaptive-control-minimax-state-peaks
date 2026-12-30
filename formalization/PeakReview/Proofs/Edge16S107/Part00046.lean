module

public import PeakReview.Proofs.Edge16S107.Part00039

/-! Terminal root 16. The kernel checks every transition on 168,428 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_22 3712 306) (Block.add data20_23 (Block.part data20_24 0 379)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 3712 306 (by decide +kernel)) (Block.ok.add holds20_23 (Block.ok.part holds20_24 0 379 (by decide +kernel))))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_21 2926 1093) (Block.part data20_22 0 3712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 2926 1093 (by decide +kernel)) (Block.ok.part holds20_22 0 3712 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_20 2355 1663) (Block.part data20_21 0 2926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 2355 1663 (by decide +kernel)) (Block.ok.part holds20_21 0 2926 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_19 1685 2333) (Block.part data20_20 0 2355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 1685 2333 (by decide +kernel)) (Block.ok.part holds20_20 0 2355 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_18 1088 2931) (Block.part data20_19 0 1685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 1088 2931 (by decide +kernel)) (Block.ok.part holds20_19 0 1685 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_17 490 3528) (Block.part data20_18 0 1088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 490 3528 (by decide +kernel)) (Block.ok.part holds20_18 0 1088 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_15 3860 159) (Block.add data20_16 (Block.part data20_17 0 490)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 3860 159 (by decide +kernel)) (Block.ok.add holds20_16 (Block.ok.part holds20_17 0 490 (by decide +kernel))))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_14 3290 728) (Block.part data20_15 0 3860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 3290 728 (by decide +kernel)) (Block.ok.part holds20_15 0 3860 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_13 2695 1324) (Block.part data20_14 0 3290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2695 1324 (by decide +kernel)) (Block.ok.part holds20_14 0 3290 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_12 2003 2015) (Block.part data20_13 0 2695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2003 2015 (by decide +kernel)) (Block.ok.part holds20_13 0 2695 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_11 1396 2622) (Block.part data20_12 0 2003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1396 2622 (by decide +kernel)) (Block.ok.part holds20_12 0 2003 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_10 800 3219) (Block.part data20_11 0 1396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 800 3219 (by decide +kernel)) (Block.ok.part holds20_11 0 1396 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_9 309 3709) (Block.part data20_10 0 800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 309 3709 (by decide +kernel)) (Block.ok.part holds20_10 0 800 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_7 3654 365) (Block.add data20_8 (Block.part data20_9 0 309)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 3654 365 (by decide +kernel)) (Block.ok.add holds20_8 (Block.ok.part holds20_9 0 309 (by decide +kernel))))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_6 2998 1020) (Block.part data20_7 0 3654))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 2998 1020 (by decide +kernel)) (Block.ok.part holds20_7 0 3654 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 2363 1656) (Block.part data20_6 0 2998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2363 1656 (by decide +kernel)) (Block.ok.part holds20_6 0 2998 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 1745 2273) (Block.part data20_5 0 2363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1745 2273 (by decide +kernel)) (Block.ok.part holds20_5 0 2363 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 1331 2687) (Block.part data20_4 0 1745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1331 2687 (by decide +kernel)) (Block.ok.part holds20_4 0 1745 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 823 3196) (Block.part data20_3 0 1331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 823 3196 (by decide +kernel)) (Block.ok.part holds20_3 0 1331 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 427 3591) (Block.part data20_2 0 823))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 427 3591 (by decide +kernel)) (Block.ok.part holds20_2 0 823 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 427 (by decide +kernel)))

theorem holds18_92 : Block.ok 16 data18_92 :=
  Block.pass (b := (Block.add (Block.part data19_118 3468 561) data19_119)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_118 3468 561 (by decide +kernel)) holds19_119)

theorem holds18_91 : Block.ok 16 data18_91 :=
  Block.pass (b := (Block.add (Block.part data19_117 2716 1313) (Block.part data19_118 0 3468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_117 2716 1313 (by decide +kernel)) (Block.ok.part holds19_118 0 3468 (by decide +kernel)))

theorem holds18_90 : Block.ok 16 data18_90 :=
  Block.pass (b := (Block.add (Block.part data19_116 1951 2078) (Block.part data19_117 0 2716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_116 1951 2078 (by decide +kernel)) (Block.ok.part holds19_117 0 2716 (by decide +kernel)))

theorem holds18_89 : Block.ok 16 data18_89 :=
  Block.pass (b := (Block.add (Block.part data19_115 1272 2757) (Block.part data19_116 0 1951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_115 1272 2757 (by decide +kernel)) (Block.ok.part holds19_116 0 1951 (by decide +kernel)))

theorem holds18_88 : Block.ok 16 data18_88 :=
  Block.pass (b := (Block.add (Block.part data19_114 360 3668) (Block.part data19_115 0 1272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_114 360 3668 (by decide +kernel)) (Block.ok.part holds19_115 0 1272 (by decide +kernel)))

theorem holds18_87 : Block.ok 16 data18_87 :=
  Block.pass (b := (Block.add (Block.part data19_112 3578 451) (Block.add data19_113 (Block.part data19_114 0 360)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_112 3578 451 (by decide +kernel)) (Block.ok.add holds19_113 (Block.ok.part holds19_114 0 360 (by decide +kernel))))

theorem holds18_86 : Block.ok 16 data18_86 :=
  Block.pass (b := (Block.add (Block.part data19_111 2723 1306) (Block.part data19_112 0 3578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_111 2723 1306 (by decide +kernel)) (Block.ok.part holds19_112 0 3578 (by decide +kernel)))

theorem holds18_85 : Block.ok 16 data18_85 :=
  Block.pass (b := (Block.add (Block.part data19_110 1893 2136) (Block.part data19_111 0 2723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_110 1893 2136 (by decide +kernel)) (Block.ok.part holds19_111 0 2723 (by decide +kernel)))

theorem holds18_84 : Block.ok 16 data18_84 :=
  Block.pass (b := (Block.add (Block.part data19_109 1138 2891) (Block.part data19_110 0 1893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_109 1138 2891 (by decide +kernel)) (Block.ok.part holds19_110 0 1893 (by decide +kernel)))

theorem holds18_83 : Block.ok 16 data18_83 :=
  Block.pass (b := (Block.add (Block.part data19_108 234 3794) (Block.part data19_109 0 1138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_108 234 3794 (by decide +kernel)) (Block.ok.part holds19_109 0 1138 (by decide +kernel)))

theorem holds18_82 : Block.ok 16 data18_82 :=
  Block.pass (b := (Block.add (Block.part data19_106 3406 623) (Block.add data19_107 (Block.part data19_108 0 234)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_106 3406 623 (by decide +kernel)) (Block.ok.add holds19_107 (Block.ok.part holds19_108 0 234 (by decide +kernel))))

theorem holds18_81 : Block.ok 16 data18_81 :=
  Block.pass (b := (Block.add (Block.part data19_105 2498 1531) (Block.part data19_106 0 3406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_105 2498 1531 (by decide +kernel)) (Block.ok.part holds19_106 0 3406 (by decide +kernel)))

theorem holds18_80 : Block.ok 16 data18_80 :=
  Block.pass (b := (Block.add (Block.part data19_104 1522 2507) (Block.part data19_105 0 2498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_104 1522 2507 (by decide +kernel)) (Block.ok.part holds19_105 0 2498 (by decide +kernel)))

theorem holds18_79 : Block.ok 16 data18_79 :=
  Block.pass (b := (Block.add (Block.part data19_103 571 3458) (Block.part data19_104 0 1522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_103 571 3458 (by decide +kernel)) (Block.ok.part holds19_104 0 1522 (by decide +kernel)))

theorem holds18_78 : Block.ok 16 data18_78 :=
  Block.pass (b := (Block.add (Block.part data19_101 3722 307) (Block.add data19_102 (Block.part data19_103 0 571)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_101 3722 307 (by decide +kernel)) (Block.ok.add holds19_102 (Block.ok.part holds19_103 0 571 (by decide +kernel))))

theorem holds18_77 : Block.ok 16 data18_77 :=
  Block.pass (b := (Block.add (Block.part data19_100 2763 1266) (Block.part data19_101 0 3722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_100 2763 1266 (by decide +kernel)) (Block.ok.part holds19_101 0 3722 (by decide +kernel)))

theorem holds18_76 : Block.ok 16 data18_76 :=
  Block.pass (b := (Block.add (Block.part data19_99 1766 2263) (Block.part data19_100 0 2763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_99 1766 2263 (by decide +kernel)) (Block.ok.part holds19_100 0 2763 (by decide +kernel)))

theorem holds18_75 : Block.ok 16 data18_75 :=
  Block.pass (b := (Block.add (Block.part data19_98 681 3348) (Block.part data19_99 0 1766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_98 681 3348 (by decide +kernel)) (Block.ok.part holds19_99 0 1766 (by decide +kernel)))

theorem holds18_74 : Block.ok 16 data18_74 :=
  Block.pass (b := (Block.add (Block.part data19_96 3700 329) (Block.add data19_97 (Block.part data19_98 0 681)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_96 3700 329 (by decide +kernel)) (Block.ok.add holds19_97 (Block.ok.part holds19_98 0 681 (by decide +kernel))))

theorem holds18_73 : Block.ok 16 data18_73 :=
  Block.pass (b := (Block.add (Block.part data19_95 2665 1364) (Block.part data19_96 0 3700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_95 2665 1364 (by decide +kernel)) (Block.ok.part holds19_96 0 3700 (by decide +kernel)))

theorem holds18_72 : Block.ok 16 data18_72 :=
  Block.pass (b := (Block.add (Block.part data19_94 1527 2502) (Block.part data19_95 0 2665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_94 1527 2502 (by decide +kernel)) (Block.ok.part holds19_95 0 2665 (by decide +kernel)))
