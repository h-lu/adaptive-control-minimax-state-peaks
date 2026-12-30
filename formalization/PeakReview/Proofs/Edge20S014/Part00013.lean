module

public import PeakReview.Proofs.Edge20S014.Part00006

/-! Terminal root 20. The kernel checks every transition on 167,685 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_37 : Block.ok 20 data18_37 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S002.data0_8 2157 1843) (Block.part Edge20S014S002.data0_9 0 1586))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S002.holds0_8 2157 1843 (by decide +kernel)) (Block.ok.part Edge20S014S002.holds0_9 0 1586 (by decide +kernel)))

theorem holds18_36 : Block.ok 20 data18_36 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S002.data0_7 2783 1217) (Block.part Edge20S014S002.data0_8 0 2157))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S002.holds0_7 2783 1217 (by decide +kernel)) (Block.ok.part Edge20S014S002.holds0_8 0 2157 (by decide +kernel)))

theorem holds18_35 : Block.ok 20 data18_35 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S002.data0_6 3222 777) (Block.part Edge20S014S002.data0_7 0 2783))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S002.holds0_6 3222 777 (by decide +kernel)) (Block.ok.part Edge20S014S002.holds0_7 0 2783 (by decide +kernel)))

theorem holds18_34 : Block.ok 20 data18_34 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S002.data0_5 3630 370) (Block.part Edge20S014S002.data0_6 0 3222))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S002.holds0_5 3630 370 (by decide +kernel)) (Block.ok.part Edge20S014S002.holds0_6 0 3222 (by decide +kernel)))

theorem holds18_33 : Block.ok 20 data18_33 :=
  Block.pass (b := (Block.part Edge20S014S002.data0_5 118 3512)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S014S002.holds0_5 118 3512 (by decide +kernel))

theorem holds18_32 : Block.ok 20 data18_32 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S002.data0_4 655 3345) (Block.part Edge20S014S002.data0_5 0 118))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S002.holds0_4 655 3345 (by decide +kernel)) (Block.ok.part Edge20S014S002.holds0_5 0 118 (by decide +kernel)))

theorem holds18_31 : Block.ok 20 data18_31 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S002.data0_3 1167 2833) (Block.part Edge20S014S002.data0_4 0 655))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S002.holds0_3 1167 2833 (by decide +kernel)) (Block.ok.part Edge20S014S002.holds0_4 0 655 (by decide +kernel)))

theorem holds18_30 : Block.ok 20 data18_30 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S002.data0_2 1807 2193) (Block.part Edge20S014S002.data0_3 0 1167))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S002.holds0_2 1807 2193 (by decide +kernel)) (Block.ok.part Edge20S014S002.holds0_3 0 1167 (by decide +kernel)))

theorem holds18_29 : Block.ok 20 data18_29 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S002.data0_1 2653 1347) (Block.part Edge20S014S002.data0_2 0 1807))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S002.holds0_1 2653 1347 (by decide +kernel)) (Block.ok.part Edge20S014S002.holds0_2 0 1807 (by decide +kernel)))

theorem holds18_28 : Block.ok 20 data18_28 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S002.data0_0 3560 439) (Block.part Edge20S014S002.data0_1 0 2653))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S002.holds0_0 3560 439 (by decide +kernel)) (Block.ok.part Edge20S014S002.holds0_1 0 2653 (by decide +kernel)))

theorem holds18_27 : Block.ok 20 data18_27 :=
  Block.pass (b := (Block.part Edge20S014S002.data0_0 357 3203)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S014S002.holds0_0 357 3203 (by decide +kernel))

theorem holds18_26 : Block.ok 20 data18_26 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S001.data0_11 1088 2912) (Block.part Edge20S014S002.data0_0 0 357))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S001.holds0_11 1088 2912 (by decide +kernel)) (Block.ok.part Edge20S014S002.holds0_0 0 357 (by decide +kernel)))

theorem holds18_25 : Block.ok 20 data18_25 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S001.data0_10 1778 2222) (Block.part Edge20S014S001.data0_11 0 1088))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S001.holds0_10 1778 2222 (by decide +kernel)) (Block.ok.part Edge20S014S001.holds0_11 0 1088 (by decide +kernel)))

theorem holds18_24 : Block.ok 20 data18_24 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S001.data0_9 2415 1585) (Block.part Edge20S014S001.data0_10 0 1778))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S001.holds0_9 2415 1585 (by decide +kernel)) (Block.ok.part Edge20S014S001.holds0_10 0 1778 (by decide +kernel)))

theorem holds18_23 : Block.ok 20 data18_23 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S001.data0_8 3027 973) (Block.part Edge20S014S001.data0_9 0 2415))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S001.holds0_8 3027 973 (by decide +kernel)) (Block.ok.part Edge20S014S001.holds0_9 0 2415 (by decide +kernel)))

theorem holds18_22 : Block.ok 20 data18_22 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S001.data0_7 3512 488) (Block.part Edge20S014S001.data0_8 0 3027))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S001.holds0_7 3512 488 (by decide +kernel)) (Block.ok.part Edge20S014S001.holds0_8 0 3027 (by decide +kernel)))

theorem holds18_21 : Block.ok 20 data18_21 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S001.data0_6 3842 158) (Block.part Edge20S014S001.data0_7 0 3512))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S001.holds0_6 3842 158 (by decide +kernel)) (Block.ok.part Edge20S014S001.holds0_7 0 3512 (by decide +kernel)))

theorem holds18_20 : Block.ok 20 data18_20 :=
  Block.pass (b := (Block.part Edge20S014S001.data0_6 334 3508)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S014S001.holds0_6 334 3508 (by decide +kernel))

theorem holds18_19 : Block.ok 20 data18_19 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S001.data0_5 749 3251) (Block.part Edge20S014S001.data0_6 0 334))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S001.holds0_5 749 3251 (by decide +kernel)) (Block.ok.part Edge20S014S001.holds0_6 0 334 (by decide +kernel)))

theorem holds18_18 : Block.ok 20 data18_18 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S001.data0_4 1005 2995) (Block.part Edge20S014S001.data0_5 0 749))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S001.holds0_4 1005 2995 (by decide +kernel)) (Block.ok.part Edge20S014S001.holds0_5 0 749 (by decide +kernel)))

theorem holds18_17 : Block.ok 20 data18_17 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S001.data0_3 1009 2991) (Block.part Edge20S014S001.data0_4 0 1005))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S001.holds0_3 1009 2991 (by decide +kernel)) (Block.ok.part Edge20S014S001.holds0_4 0 1005 (by decide +kernel)))

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S001.data0_2 1065 2935) (Block.part Edge20S014S001.data0_3 0 1009))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S001.holds0_2 1065 2935 (by decide +kernel)) (Block.ok.part Edge20S014S001.holds0_3 0 1009 (by decide +kernel)))

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S001.data0_1 1121 2879) (Block.part Edge20S014S001.data0_2 0 1065))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S001.holds0_1 1121 2879 (by decide +kernel)) (Block.ok.part Edge20S014S001.holds0_2 0 1065 (by decide +kernel)))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S001.data0_0 1247 2752) (Block.part Edge20S014S001.data0_1 0 1121))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S001.holds0_0 1247 2752 (by decide +kernel)) (Block.ok.part Edge20S014S001.holds0_1 0 1121 (by decide +kernel)))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S000.data0_11 1574 2426) (Block.part Edge20S014S001.data0_0 0 1247))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S000.holds0_11 1574 2426 (by decide +kernel)) (Block.ok.part Edge20S014S001.holds0_0 0 1247 (by decide +kernel)))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S000.data0_10 1957 2043) (Block.part Edge20S014S000.data0_11 0 1574))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S000.holds0_10 1957 2043 (by decide +kernel)) (Block.ok.part Edge20S014S000.holds0_11 0 1574 (by decide +kernel)))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S000.data0_9 2406 1594) (Block.part Edge20S014S000.data0_10 0 1957))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S000.holds0_9 2406 1594 (by decide +kernel)) (Block.ok.part Edge20S014S000.holds0_10 0 1957 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S000.data0_8 2800 1200) (Block.part Edge20S014S000.data0_9 0 2406))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S000.holds0_8 2800 1200 (by decide +kernel)) (Block.ok.part Edge20S014S000.holds0_9 0 2406 (by decide +kernel)))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S000.data0_7 3251 749) (Block.part Edge20S014S000.data0_8 0 2800))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S000.holds0_7 3251 749 (by decide +kernel)) (Block.ok.part Edge20S014S000.holds0_8 0 2800 (by decide +kernel)))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S000.data0_6 3760 239) (Block.part Edge20S014S000.data0_7 0 3251))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S000.holds0_6 3760 239 (by decide +kernel)) (Block.ok.part Edge20S014S000.holds0_7 0 3251 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.part Edge20S014S000.data0_6 316 3444)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S014S000.holds0_6 316 3444 (by decide +kernel))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S000.data0_5 795 3205) (Block.part Edge20S014S000.data0_6 0 316))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S000.holds0_5 795 3205 (by decide +kernel)) (Block.ok.part Edge20S014S000.holds0_6 0 316 (by decide +kernel)))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S000.data0_4 1362 2638) (Block.part Edge20S014S000.data0_5 0 795))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S000.holds0_4 1362 2638 (by decide +kernel)) (Block.ok.part Edge20S014S000.holds0_5 0 795 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S000.data0_3 1847 2153) (Block.part Edge20S014S000.data0_4 0 1362))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S000.holds0_3 1847 2153 (by decide +kernel)) (Block.ok.part Edge20S014S000.holds0_4 0 1362 (by decide +kernel)))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S000.data0_2 2331 1669) (Block.part Edge20S014S000.data0_3 0 1847))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S000.holds0_2 2331 1669 (by decide +kernel)) (Block.ok.part Edge20S014S000.holds0_3 0 1847 (by decide +kernel)))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S000.data0_1 2804 1196) (Block.part Edge20S014S000.data0_2 0 2331))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S000.holds0_1 2804 1196 (by decide +kernel)) (Block.ok.part Edge20S014S000.holds0_2 0 2331 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S000.data0_0 3339 660) (Block.part Edge20S014S000.data0_1 0 2804))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S000.holds0_0 3339 660 (by decide +kernel)) (Block.ok.part Edge20S014S000.holds0_1 0 2804 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part Edge20S014S000.data0_0 0 3339)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S014S000.holds0_0 0 3339 (by decide +kernel))

theorem holds17_80 : Block.ok 20 data17_80 :=
  Block.pass (b := (Block.part data18_79 358 3636)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_79 358 3636 (by decide +kernel))

theorem holds17_79 : Block.ok 20 data17_79 :=
  Block.pass (b := (Block.add (Block.part data18_78 767 3226) (Block.part data18_79 0 358))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_78 767 3226 (by decide +kernel)) (Block.ok.part holds18_79 0 358 (by decide +kernel)))

theorem holds17_78 : Block.ok 20 data17_78 :=
  Block.pass (b := (Block.add (Block.part data18_77 1020 2973) (Block.part data18_78 0 767))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_77 1020 2973 (by decide +kernel)) (Block.ok.part holds18_78 0 767 (by decide +kernel)))

theorem holds17_77 : Block.ok 20 data17_77 :=
  Block.pass (b := (Block.add (Block.part data18_76 1253 2740) (Block.part data18_77 0 1020))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_76 1253 2740 (by decide +kernel)) (Block.ok.part holds18_77 0 1020 (by decide +kernel)))
