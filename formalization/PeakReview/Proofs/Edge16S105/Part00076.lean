module

public import PeakReview.Proofs.Edge16S105.Part00069

/-! Terminal root 16. The kernel checks every transition on 165,054 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S105
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_16 1035 2993) (Block.part data18_17 0 2252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 1035 2993 (by decide +kernel)) (Block.ok.part holds18_17 0 2252 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_14 3694 334) (Block.add data18_15 (Block.part data18_16 0 1035)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3694 334 (by decide +kernel)) (Block.ok.add holds18_15 (Block.ok.part holds18_16 0 1035 (by decide +kernel))))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_13 2289 1740) (Block.part data18_14 0 3694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 2289 1740 (by decide +kernel)) (Block.ok.part holds18_14 0 3694 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_12 854 3174) (Block.part data18_13 0 2289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 854 3174 (by decide +kernel)) (Block.ok.part holds18_13 0 2289 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_10 3501 527) (Block.add data18_11 (Block.part data18_12 0 854)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 3501 527 (by decide +kernel)) (Block.ok.add holds18_11 (Block.ok.part holds18_12 0 854 (by decide +kernel))))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_9 2114 1915) (Block.part data18_10 0 3501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 2114 1915 (by decide +kernel)) (Block.ok.part holds18_10 0 3501 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_8 650 3378) (Block.part data18_9 0 2114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 650 3378 (by decide +kernel)) (Block.ok.part holds18_9 0 2114 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 3350 678) (Block.add data18_7 (Block.part data18_8 0 650)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 3350 678 (by decide +kernel)) (Block.ok.add holds18_7 (Block.ok.part holds18_8 0 650 (by decide +kernel))))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 1986 2043) (Block.part data18_6 0 3350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 1986 2043 (by decide +kernel)) (Block.ok.part holds18_6 0 3350 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_4 483 3545) (Block.part data18_5 0 1986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 483 3545 (by decide +kernel)) (Block.ok.part holds18_5 0 1986 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2961 1067) (Block.add data18_3 (Block.part data18_4 0 483)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2961 1067 (by decide +kernel)) (Block.ok.add holds18_3 (Block.ok.part holds18_4 0 483 (by decide +kernel))))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1480 2549) (Block.part data18_2 0 2961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1480 2549 (by decide +kernel)) (Block.ok.part holds18_2 0 2961 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1480 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_30 3120 808) data17_31)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 3120 808 (by decide +kernel)) holds17_31)

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_29 2175 1753) (Block.part data17_30 0 3120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 2175 1753 (by decide +kernel)) (Block.ok.part holds17_30 0 3120 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_28 1140 2788) (Block.part data17_29 0 2175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 1140 2788 (by decide +kernel)) (Block.ok.part holds17_29 0 2175 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_26 3926 2) (Block.add data17_27 (Block.part data17_28 0 1140)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 3926 2 (by decide +kernel)) (Block.ok.add holds17_27 (Block.ok.part holds17_28 0 1140 (by decide +kernel))))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_25 2647 1281) (Block.part data17_26 0 3926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 2647 1281 (by decide +kernel)) (Block.ok.part holds17_26 0 3926 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_24 1278 2650) (Block.part data17_25 0 2647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 1278 2650 (by decide +kernel)) (Block.ok.part holds17_25 0 2647 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_22 3813 115) (Block.add data17_23 (Block.part data17_24 0 1278)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 3813 115 (by decide +kernel)) (Block.ok.add holds17_23 (Block.ok.part holds17_24 0 1278 (by decide +kernel))))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_21 2372 1556) (Block.part data17_22 0 3813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 2372 1556 (by decide +kernel)) (Block.ok.part holds17_22 0 3813 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_20 805 3123) (Block.part data17_21 0 2372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 805 3123 (by decide +kernel)) (Block.ok.part holds17_21 0 2372 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_18 3145 783) (Block.add data17_19 (Block.part data17_20 0 805)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 3145 783 (by decide +kernel)) (Block.ok.add holds17_19 (Block.ok.part holds17_20 0 805 (by decide +kernel))))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_17 1459 2469) (Block.part data17_18 0 3145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 1459 2469 (by decide +kernel)) (Block.ok.part holds17_18 0 3145 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_15 3694 235) (Block.add data17_16 (Block.part data17_17 0 1459)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 3694 235 (by decide +kernel)) (Block.ok.add holds17_16 (Block.ok.part holds17_17 0 1459 (by decide +kernel))))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_14 1909 2019) (Block.part data17_15 0 3694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 1909 2019 (by decide +kernel)) (Block.ok.part holds17_15 0 3694 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_13 301 3627) (Block.part data17_14 0 1909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 301 3627 (by decide +kernel)) (Block.ok.part holds17_14 0 1909 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_11 2509 1419) (Block.add data17_12 (Block.part data17_13 0 301)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2509 1419 (by decide +kernel)) (Block.ok.add holds17_12 (Block.ok.part holds17_13 0 301 (by decide +kernel))))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_10 713 3215) (Block.part data17_11 0 2509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 713 3215 (by decide +kernel)) (Block.ok.part holds17_11 0 2509 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_8 2911 1017) (Block.add data17_9 (Block.part data17_10 0 713)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 2911 1017 (by decide +kernel)) (Block.ok.add holds17_9 (Block.ok.part holds17_10 0 713 (by decide +kernel))))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_7 1087 2842) (Block.part data17_8 0 2911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1087 2842 (by decide +kernel)) (Block.ok.part holds17_8 0 2911 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 3152 776) (Block.add data17_6 (Block.part data17_7 0 1087)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 3152 776 (by decide +kernel)) (Block.ok.add holds17_6 (Block.ok.part holds17_7 0 1087 (by decide +kernel))))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_4 1495 2433) (Block.part data17_5 0 3152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 1495 2433 (by decide +kernel)) (Block.ok.part holds17_5 0 3152 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 3605 323) (Block.add data17_3 (Block.part data17_4 0 1495)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 3605 323 (by decide +kernel)) (Block.ok.add holds17_3 (Block.ok.part holds17_4 0 1495 (by decide +kernel))))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1800 2128) (Block.part data17_2 0 3605))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1800 2128 (by decide +kernel)) (Block.ok.part holds17_2 0 3605 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1800 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_21 3309 637) data16_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 3309 637 (by decide +kernel)) holds16_22)

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_20 2529 1417) (Block.part data16_21 0 3309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 2529 1417 (by decide +kernel)) (Block.ok.part holds16_21 0 3309 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_19 1710 2235) (Block.part data16_20 0 2529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 1710 2235 (by decide +kernel)) (Block.ok.part holds16_20 0 2529 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_18 662 3284) (Block.part data16_19 0 1710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 662 3284 (by decide +kernel)) (Block.ok.part holds16_19 0 1710 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_16 3276 670) (Block.add data16_17 (Block.part data16_18 0 662)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 3276 670 (by decide +kernel)) (Block.ok.add holds16_17 (Block.ok.part holds16_18 0 662 (by decide +kernel))))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_15 1885 2060) (Block.part data16_16 0 3276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 1885 2060 (by decide +kernel)) (Block.ok.part holds16_16 0 3276 (by decide +kernel)))
