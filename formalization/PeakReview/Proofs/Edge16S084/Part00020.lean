module

public import PeakReview.Proofs.Edge16S084.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,572 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S002.data0_1 55 3773) (Block.part Edge16S084S002.data0_2 0 76))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S002.holds0_1 55 3773 (by decide +kernel)) (Block.ok.part Edge16S084S002.holds0_2 0 76 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S002.data0_0 71 3757) (Block.part Edge16S084S002.data0_1 0 55))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S002.holds0_0 71 3757 (by decide +kernel)) (Block.ok.part Edge16S084S002.holds0_1 0 55 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S001.data0_11 3760 68) (Block.add Edge16S084S001.data0_12 (Block.part Edge16S084S002.data0_0 0 71)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S001.holds0_11 3760 68 (by decide +kernel)) (Block.ok.add Edge16S084S001.holds0_12 (Block.ok.part Edge16S084S002.holds0_0 0 71 (by decide +kernel))))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.part Edge16S084S001.data0_11 4 3756)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S084S001.holds0_11 4 3756 (by decide +kernel))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S001.data0_10 24 3804) (Block.part Edge16S084S001.data0_11 0 4))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S001.holds0_10 24 3804 (by decide +kernel)) (Block.ok.part Edge16S084S001.holds0_11 0 4 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S001.data0_9 96 3732) (Block.part Edge16S084S001.data0_10 0 24))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S001.holds0_9 96 3732 (by decide +kernel)) (Block.ok.part Edge16S084S001.holds0_10 0 24 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S001.data0_8 122 3706) (Block.part Edge16S084S001.data0_9 0 96))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S001.holds0_8 122 3706 (by decide +kernel)) (Block.ok.part Edge16S084S001.holds0_9 0 96 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S001.data0_7 63 3765) (Block.part Edge16S084S001.data0_8 0 122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S001.holds0_7 63 3765 (by decide +kernel)) (Block.ok.part Edge16S084S001.holds0_8 0 122 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S001.data0_6 126 3702) (Block.part Edge16S084S001.data0_7 0 63))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S001.holds0_6 126 3702 (by decide +kernel)) (Block.ok.part Edge16S084S001.holds0_7 0 63 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S001.data0_5 354 3474) (Block.part Edge16S084S001.data0_6 0 126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S001.holds0_5 354 3474 (by decide +kernel)) (Block.ok.part Edge16S084S001.holds0_6 0 126 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S001.data0_4 543 3285) (Block.part Edge16S084S001.data0_5 0 354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S001.holds0_4 543 3285 (by decide +kernel)) (Block.ok.part Edge16S084S001.holds0_5 0 354 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S001.data0_3 599 3229) (Block.part Edge16S084S001.data0_4 0 543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S001.holds0_3 599 3229 (by decide +kernel)) (Block.ok.part Edge16S084S001.holds0_4 0 543 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S001.data0_2 579 3249) (Block.part Edge16S084S001.data0_3 0 599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S001.holds0_2 579 3249 (by decide +kernel)) (Block.ok.part Edge16S084S001.holds0_3 0 599 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S001.data0_1 586 3242) (Block.part Edge16S084S001.data0_2 0 579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S001.holds0_1 586 3242 (by decide +kernel)) (Block.ok.part Edge16S084S001.holds0_2 0 579 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S001.data0_0 566 3262) (Block.part Edge16S084S001.data0_1 0 586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S001.holds0_0 566 3262 (by decide +kernel)) (Block.ok.part Edge16S084S001.holds0_1 0 586 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S000.data0_12 663 3166) (Block.part Edge16S084S001.data0_0 0 566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S000.holds0_12 663 3166 (by decide +kernel)) (Block.ok.part Edge16S084S001.holds0_0 0 566 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S000.data0_11 672 3156) (Block.part Edge16S084S000.data0_12 0 663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S000.holds0_11 672 3156 (by decide +kernel)) (Block.ok.part Edge16S084S000.holds0_12 0 663 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S000.data0_10 820 3008) (Block.part Edge16S084S000.data0_11 0 672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S000.holds0_10 820 3008 (by decide +kernel)) (Block.ok.part Edge16S084S000.holds0_11 0 672 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S000.data0_9 1011 2817) (Block.part Edge16S084S000.data0_10 0 820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S000.holds0_9 1011 2817 (by decide +kernel)) (Block.ok.part Edge16S084S000.holds0_10 0 820 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S000.data0_8 1115 2713) (Block.part Edge16S084S000.data0_9 0 1011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S000.holds0_8 1115 2713 (by decide +kernel)) (Block.ok.part Edge16S084S000.holds0_9 0 1011 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S000.data0_7 1244 2584) (Block.part Edge16S084S000.data0_8 0 1115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S000.holds0_7 1244 2584 (by decide +kernel)) (Block.ok.part Edge16S084S000.holds0_8 0 1115 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S000.data0_6 1498 2330) (Block.part Edge16S084S000.data0_7 0 1244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S000.holds0_6 1498 2330 (by decide +kernel)) (Block.ok.part Edge16S084S000.holds0_7 0 1244 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S000.data0_5 1753 2075) (Block.part Edge16S084S000.data0_6 0 1498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S000.holds0_5 1753 2075 (by decide +kernel)) (Block.ok.part Edge16S084S000.holds0_6 0 1498 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S000.data0_4 1969 1859) (Block.part Edge16S084S000.data0_5 0 1753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S000.holds0_4 1969 1859 (by decide +kernel)) (Block.ok.part Edge16S084S000.holds0_5 0 1753 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S000.data0_3 2304 1524) (Block.part Edge16S084S000.data0_4 0 1969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S000.holds0_3 2304 1524 (by decide +kernel)) (Block.ok.part Edge16S084S000.holds0_4 0 1969 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S000.data0_2 2714 1114) (Block.part Edge16S084S000.data0_3 0 2304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S000.holds0_2 2714 1114 (by decide +kernel)) (Block.ok.part Edge16S084S000.holds0_3 0 2304 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S000.data0_1 3121 707) (Block.part Edge16S084S000.data0_2 0 2714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S000.holds0_1 3121 707 (by decide +kernel)) (Block.ok.part Edge16S084S000.holds0_2 0 2714 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S000.data0_0 3536 292) (Block.part Edge16S084S000.data0_1 0 3121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S000.holds0_0 3536 292 (by decide +kernel)) (Block.ok.part Edge16S084S000.holds0_1 0 3121 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part Edge16S084S000.data0_0 0 3536)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S084S000.holds0_0 0 3536 (by decide +kernel))

theorem holds20_110 : Block.ok 16 data20_110 :=
  Block.pass (b := (Block.part data21_112 474 3540)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_112 474 3540 (by decide +kernel))

theorem holds20_109 : Block.ok 16 data20_109 :=
  Block.pass (b := (Block.add (Block.part data21_111 806 3208) (Block.part data21_112 0 474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_111 806 3208 (by decide +kernel)) (Block.ok.part holds21_112 0 474 (by decide +kernel)))

theorem holds20_108 : Block.ok 16 data20_108 :=
  Block.pass (b := (Block.add (Block.part data21_110 1063 2951) (Block.part data21_111 0 806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_110 1063 2951 (by decide +kernel)) (Block.ok.part holds21_111 0 806 (by decide +kernel)))

theorem holds20_107 : Block.ok 16 data20_107 :=
  Block.pass (b := (Block.add (Block.part data21_109 1332 2682) (Block.part data21_110 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_109 1332 2682 (by decide +kernel)) (Block.ok.part holds21_110 0 1063 (by decide +kernel)))

theorem holds20_106 : Block.ok 16 data20_106 :=
  Block.pass (b := (Block.add (Block.part data21_108 1495 2519) (Block.part data21_109 0 1332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_108 1495 2519 (by decide +kernel)) (Block.ok.part holds21_109 0 1332 (by decide +kernel)))

theorem holds20_105 : Block.ok 16 data20_105 :=
  Block.pass (b := (Block.add (Block.part data21_107 1655 2359) (Block.part data21_108 0 1495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_107 1655 2359 (by decide +kernel)) (Block.ok.part holds21_108 0 1495 (by decide +kernel)))

theorem holds20_104 : Block.ok 16 data20_104 :=
  Block.pass (b := (Block.add (Block.part data21_106 1730 2284) (Block.part data21_107 0 1655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_106 1730 2284 (by decide +kernel)) (Block.ok.part holds21_107 0 1655 (by decide +kernel)))

theorem holds20_103 : Block.ok 16 data20_103 :=
  Block.pass (b := (Block.add (Block.part data21_105 1755 2259) (Block.part data21_106 0 1730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_105 1755 2259 (by decide +kernel)) (Block.ok.part holds21_106 0 1730 (by decide +kernel)))

theorem holds20_102 : Block.ok 16 data20_102 :=
  Block.pass (b := (Block.add (Block.part data21_104 1743 2271) (Block.part data21_105 0 1755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_104 1743 2271 (by decide +kernel)) (Block.ok.part holds21_105 0 1755 (by decide +kernel)))

theorem holds20_101 : Block.ok 16 data20_101 :=
  Block.pass (b := (Block.add (Block.part data21_103 1576 2438) (Block.part data21_104 0 1743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_103 1576 2438 (by decide +kernel)) (Block.ok.part holds21_104 0 1743 (by decide +kernel)))

theorem holds20_100 : Block.ok 16 data20_100 :=
  Block.pass (b := (Block.add (Block.part data21_102 1477 2537) (Block.part data21_103 0 1576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_102 1477 2537 (by decide +kernel)) (Block.ok.part holds21_103 0 1576 (by decide +kernel)))

theorem holds20_99 : Block.ok 16 data20_99 :=
  Block.pass (b := (Block.add (Block.part data21_101 1553 2461) (Block.part data21_102 0 1477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_101 1553 2461 (by decide +kernel)) (Block.ok.part holds21_102 0 1477 (by decide +kernel)))

theorem holds20_98 : Block.ok 16 data20_98 :=
  Block.pass (b := (Block.add (Block.part data21_100 1526 2488) (Block.part data21_101 0 1553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_100 1526 2488 (by decide +kernel)) (Block.ok.part holds21_101 0 1553 (by decide +kernel)))
