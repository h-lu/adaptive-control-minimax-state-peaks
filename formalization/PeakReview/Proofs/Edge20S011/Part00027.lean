module

public import PeakReview.Proofs.Edge20S011.Part00020

/-! Terminal root 20. The kernel checks every transition on 165,703 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_34 : Block.ok 20 data18_34 :=
  Block.pass (b := (Block.part data19_28 651 2970)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_28 651 2970 (by decide +kernel))

theorem holds18_33 : Block.ok 20 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_27 1583 2385) (Block.part data19_28 0 651))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 1583 2385 (by decide +kernel)) (Block.ok.part holds19_28 0 651 (by decide +kernel)))

theorem holds18_32 : Block.ok 20 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_26 2450 1518) (Block.part data19_27 0 1583))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 2450 1518 (by decide +kernel)) (Block.ok.part holds19_27 0 1583 (by decide +kernel)))

theorem holds18_31 : Block.ok 20 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_25 3299 670) (Block.part data19_26 0 2450))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 3299 670 (by decide +kernel)) (Block.ok.part holds19_26 0 2450 (by decide +kernel)))

theorem holds18_30 : Block.ok 20 data18_30 :=
  Block.pass (b := (Block.part data19_25 82 3217)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_25 82 3217 (by decide +kernel))

theorem holds18_29 : Block.ok 20 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_24 869 3099) (Block.part data19_25 0 82))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 869 3099 (by decide +kernel)) (Block.ok.part holds19_25 0 82 (by decide +kernel)))

theorem holds18_28 : Block.ok 20 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_23 1610 2358) (Block.part data19_24 0 869))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 1610 2358 (by decide +kernel)) (Block.ok.part holds19_24 0 869 (by decide +kernel)))

theorem holds18_27 : Block.ok 20 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_22 2361 1608) (Block.part data19_23 0 1610))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 2361 1608 (by decide +kernel)) (Block.ok.part holds19_23 0 1610 (by decide +kernel)))

theorem holds18_26 : Block.ok 20 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_21 2868 1100) (Block.part data19_22 0 2361))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 2868 1100 (by decide +kernel)) (Block.ok.part holds19_22 0 2361 (by decide +kernel)))

theorem holds18_25 : Block.ok 20 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_20 3254 714) (Block.part data19_21 0 2868))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 3254 714 (by decide +kernel)) (Block.ok.part holds19_21 0 2868 (by decide +kernel)))

theorem holds18_24 : Block.ok 20 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_19 3722 247) (Block.part data19_20 0 3254))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 3722 247 (by decide +kernel)) (Block.ok.part holds19_20 0 3254 (by decide +kernel)))

theorem holds18_23 : Block.ok 20 data18_23 :=
  Block.pass (b := (Block.part data19_19 315 3407)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_19 315 3407 (by decide +kernel))

theorem holds18_22 : Block.ok 20 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_18 626 3342) (Block.part data19_19 0 315))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 626 3342 (by decide +kernel)) (Block.ok.part holds19_19 0 315 (by decide +kernel)))

theorem holds18_21 : Block.ok 20 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_17 1052 2916) (Block.part data19_18 0 626))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 1052 2916 (by decide +kernel)) (Block.ok.part holds19_18 0 626 (by decide +kernel)))

theorem holds18_20 : Block.ok 20 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_16 1407 2561) (Block.part data19_17 0 1052))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 1407 2561 (by decide +kernel)) (Block.ok.part holds19_17 0 1052 (by decide +kernel)))

theorem holds18_19 : Block.ok 20 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_15 1623 2346) (Block.part data19_16 0 1407))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 1623 2346 (by decide +kernel)) (Block.ok.part holds19_16 0 1407 (by decide +kernel)))

theorem holds18_18 : Block.ok 20 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_14 1847 2121) (Block.part data19_15 0 1623))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 1847 2121 (by decide +kernel)) (Block.ok.part holds19_15 0 1623 (by decide +kernel)))

theorem holds18_17 : Block.ok 20 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_13 2265 1703) (Block.part data19_14 0 1847))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 2265 1703 (by decide +kernel)) (Block.ok.part holds19_14 0 1847 (by decide +kernel)))

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_12 2555 1414) (Block.part data19_13 0 2265))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 2555 1414 (by decide +kernel)) (Block.ok.part holds19_13 0 2265 (by decide +kernel)))

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_11 2943 1025) (Block.part data19_12 0 2555))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 2943 1025 (by decide +kernel)) (Block.ok.part holds19_12 0 2555 (by decide +kernel)))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_10 3304 664) (Block.part data19_11 0 2943))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 3304 664 (by decide +kernel)) (Block.ok.part holds19_11 0 2943 (by decide +kernel)))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_9 3697 272) (Block.part data19_10 0 3304))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 3697 272 (by decide +kernel)) (Block.ok.part holds19_10 0 3304 (by decide +kernel)))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.part data19_9 283 3414)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_9 283 3414 (by decide +kernel))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_8 1062 2906) (Block.part data19_9 0 283))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 1062 2906 (by decide +kernel)) (Block.ok.part holds19_9 0 283 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_7 1963 2005) (Block.part data19_8 0 1062))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 1963 2005 (by decide +kernel)) (Block.ok.part holds19_8 0 1062 (by decide +kernel)))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_6 2802 1167) (Block.part data19_7 0 1963))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 2802 1167 (by decide +kernel)) (Block.ok.part holds19_7 0 1963 (by decide +kernel)))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_5 3651 317) (Block.part data19_6 0 2802))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3651 317 (by decide +kernel)) (Block.ok.part holds19_6 0 2802 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.part data19_5 495 3156)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_5 495 3156 (by decide +kernel))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_4 1311 2657) (Block.part data19_5 0 495))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1311 2657 (by decide +kernel)) (Block.ok.part holds19_5 0 495 (by decide +kernel)))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_3 2203 1766) (Block.part data19_4 0 1311))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2203 1766 (by decide +kernel)) (Block.ok.part holds19_4 0 1311 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_2 3191 777) (Block.part data19_3 0 2203))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3191 777 (by decide +kernel)) (Block.ok.part holds19_3 0 2203 (by decide +kernel)))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.part data19_2 351 2840)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_2 351 2840 (by decide +kernel))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 1380 2588) (Block.part data19_2 0 351))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1380 2588 (by decide +kernel)) (Block.ok.part holds19_2 0 351 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2543 1425) (Block.part data19_1 0 1380))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2543 1425 (by decide +kernel)) (Block.ok.part holds19_1 0 1380 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2543)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2543 (by decide +kernel))

theorem holds17_41 : Block.ok 20 data17_41 :=
  Block.pass (b := (Block.part data18_38 24 3919)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_38 24 3919 (by decide +kernel))

theorem holds17_40 : Block.ok 20 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_37 477 3465) (Block.part data18_38 0 24))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 477 3465 (by decide +kernel)) (Block.ok.part holds18_38 0 24 (by decide +kernel)))

theorem holds17_39 : Block.ok 20 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_36 830 3112) (Block.part data18_37 0 477))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 830 3112 (by decide +kernel)) (Block.ok.part holds18_37 0 477 (by decide +kernel)))

theorem holds17_38 : Block.ok 20 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_35 1176 2767) (Block.part data18_36 0 830))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 1176 2767 (by decide +kernel)) (Block.ok.part holds18_36 0 830 (by decide +kernel)))

theorem holds17_37 : Block.ok 20 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_34 1560 2382) (Block.part data18_35 0 1176))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 1560 2382 (by decide +kernel)) (Block.ok.part holds18_35 0 1176 (by decide +kernel)))

theorem holds17_36 : Block.ok 20 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_33 2150 1792) (Block.part data18_34 0 1560))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 2150 1792 (by decide +kernel)) (Block.ok.part holds18_34 0 1560 (by decide +kernel)))

theorem holds17_35 : Block.ok 20 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_32 2715 1227) (Block.part data18_33 0 2150))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 2715 1227 (by decide +kernel)) (Block.ok.part holds18_33 0 2150 (by decide +kernel)))
