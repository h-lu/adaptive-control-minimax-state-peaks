module

public import PeakReview.Proofs.Edge16S108.Part00069

/-! Terminal root 16. The kernel checks every transition on 166,228 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S108
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1565 (by decide +kernel)))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_32 2922 1030) data17_33)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 2922 1030 (by decide +kernel)) holds17_33)

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_31 1831 2121) (Block.part data17_32 0 2922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 1831 2121 (by decide +kernel)) (Block.ok.part holds17_32 0 2922 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_30 714 3238) (Block.part data17_31 0 1831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 714 3238 (by decide +kernel)) (Block.ok.part holds17_31 0 1831 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_28 3393 559) (Block.add data17_29 (Block.part data17_30 0 714)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 3393 559 (by decide +kernel)) (Block.ok.add holds17_29 (Block.ok.part holds17_30 0 714 (by decide +kernel))))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_27 2097 1855) (Block.part data17_28 0 3393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 2097 1855 (by decide +kernel)) (Block.ok.part holds17_28 0 3393 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_26 753 3199) (Block.part data17_27 0 2097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 753 3199 (by decide +kernel)) (Block.ok.part holds17_27 0 2097 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_24 3270 682) (Block.add data17_25 (Block.part data17_26 0 753)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 3270 682 (by decide +kernel)) (Block.ok.add holds17_25 (Block.ok.part holds17_26 0 753 (by decide +kernel))))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_23 1778 2174) (Block.part data17_24 0 3270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 1778 2174 (by decide +kernel)) (Block.ok.part holds17_24 0 3270 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_22 248 3704) (Block.part data17_23 0 1778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 248 3704 (by decide +kernel)) (Block.ok.part holds17_23 0 1778 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_20 2663 1289) (Block.add data17_21 (Block.part data17_22 0 248)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 2663 1289 (by decide +kernel)) (Block.ok.add holds17_21 (Block.ok.part holds17_22 0 248 (by decide +kernel))))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_19 873 3079) (Block.part data17_20 0 2663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 873 3079 (by decide +kernel)) (Block.ok.part holds17_20 0 2663 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_17 3035 916) (Block.add data17_18 (Block.part data17_19 0 873)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 3035 916 (by decide +kernel)) (Block.ok.add holds17_18 (Block.ok.part holds17_19 0 873 (by decide +kernel))))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_16 1142 2810) (Block.part data17_17 0 3035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 1142 2810 (by decide +kernel)) (Block.ok.part holds17_17 0 3035 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_14 3148 804) (Block.add data17_15 (Block.part data17_16 0 1142)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 3148 804 (by decide +kernel)) (Block.ok.add holds17_15 (Block.ok.part holds17_16 0 1142 (by decide +kernel))))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_13 1341 2611) (Block.part data17_14 0 3148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 1341 2611 (by decide +kernel)) (Block.ok.part holds17_14 0 3148 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_11 3309 643) (Block.add data17_12 (Block.part data17_13 0 1341)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 3309 643 (by decide +kernel)) (Block.ok.add holds17_12 (Block.ok.part holds17_13 0 1341 (by decide +kernel))))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_10 1355 2597) (Block.part data17_11 0 3309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1355 2597 (by decide +kernel)) (Block.ok.part holds17_11 0 3309 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_8 3374 577) (Block.add data17_9 (Block.part data17_10 0 1355)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 3374 577 (by decide +kernel)) (Block.ok.add holds17_9 (Block.ok.part holds17_10 0 1355 (by decide +kernel))))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_7 1507 2445) (Block.part data17_8 0 3374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1507 2445 (by decide +kernel)) (Block.ok.part holds17_8 0 3374 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 3547 405) (Block.add data17_6 (Block.part data17_7 0 1507)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 3547 405 (by decide +kernel)) (Block.ok.add holds17_6 (Block.ok.part holds17_7 0 1507 (by decide +kernel))))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_4 1670 2282) (Block.part data17_5 0 3547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 1670 2282 (by decide +kernel)) (Block.ok.part holds17_5 0 3547 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 3782 170) (Block.add data17_3 (Block.part data17_4 0 1670)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 3782 170 (by decide +kernel)) (Block.ok.add holds17_3 (Block.ok.part holds17_4 0 1670 (by decide +kernel))))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1894 2058) (Block.part data17_2 0 3782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1894 2058 (by decide +kernel)) (Block.ok.part holds17_2 0 3782 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1894 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_22 2727 1207) data16_23)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 2727 1207 (by decide +kernel)) holds16_23)

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_21 1469 2465) (Block.part data16_22 0 2727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 1469 2465 (by decide +kernel)) (Block.ok.part holds16_22 0 2727 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_20 164 3770) (Block.part data16_21 0 1469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 164 3770 (by decide +kernel)) (Block.ok.part holds16_21 0 1469 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_18 2694 1240) (Block.add data16_19 (Block.part data16_20 0 164)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2694 1240 (by decide +kernel)) (Block.ok.add holds16_19 (Block.ok.part holds16_20 0 164 (by decide +kernel))))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_17 1284 2650) (Block.part data16_18 0 2694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 1284 2650 (by decide +kernel)) (Block.ok.part holds16_18 0 2694 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_15 3725 209) (Block.add data16_16 (Block.part data16_17 0 1284)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3725 209 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 1284 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_14 2242 1692) (Block.part data16_15 0 3725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 2242 1692 (by decide +kernel)) (Block.ok.part holds16_15 0 3725 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_13 702 3232) (Block.part data16_14 0 2242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 702 3232 (by decide +kernel)) (Block.ok.part holds16_14 0 2242 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 2893 1041) (Block.add data16_12 (Block.part data16_13 0 702)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 2893 1041 (by decide +kernel)) (Block.ok.add holds16_12 (Block.ok.part holds16_13 0 702 (by decide +kernel))))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_10 1080 2854) (Block.part data16_11 0 2893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 1080 2854 (by decide +kernel)) (Block.ok.part holds16_11 0 2893 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 3180 754) (Block.add data16_9 (Block.part data16_10 0 1080)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 3180 754 (by decide +kernel)) (Block.ok.add holds16_9 (Block.ok.part holds16_10 0 1080 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_7 1322 2612) (Block.part data16_8 0 3180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 1322 2612 (by decide +kernel)) (Block.ok.part holds16_8 0 3180 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 3345 589) (Block.add data16_6 (Block.part data16_7 0 1322)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3345 589 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 1322 (by decide +kernel))))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 1610 2324) (Block.part data16_5 0 3345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1610 2324 (by decide +kernel)) (Block.ok.part holds16_5 0 3345 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 3620 314) (Block.add data16_3 (Block.part data16_4 0 1610)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3620 314 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 1610 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1870 2064) (Block.part data16_2 0 3620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1870 2064 (by decide +kernel)) (Block.ok.part holds16_2 0 3620 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1870 (by decide +kernel)))
