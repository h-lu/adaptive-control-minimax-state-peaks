module

public import PeakReview.Proofs.Edge16S080.Part00062

/-! Terminal root 16. The kernel checks every transition on 166,861 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_41 2119 1844) (Block.part data18_42 0 3689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 2119 1844 (by decide +kernel)) (Block.ok.part holds18_42 0 3689 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_40 605 3359) (Block.part data18_41 0 2119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 605 3359 (by decide +kernel)) (Block.ok.part holds18_41 0 2119 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_38 3083 881) (Block.add data18_39 (Block.part data18_40 0 605)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 3083 881 (by decide +kernel)) (Block.ok.add holds18_39 (Block.ok.part holds18_40 0 605 (by decide +kernel))))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_37 1747 2216) (Block.part data18_38 0 3083))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 1747 2216 (by decide +kernel)) (Block.ok.part holds18_38 0 3083 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_36 286 3677) (Block.part data18_37 0 1747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 286 3677 (by decide +kernel)) (Block.ok.part holds18_37 0 1747 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_34 2860 1103) (Block.add data18_35 (Block.part data18_36 0 286)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 2860 1103 (by decide +kernel)) (Block.ok.add holds18_35 (Block.ok.part holds18_36 0 286 (by decide +kernel))))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_33 1424 2540) (Block.part data18_34 0 2860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 1424 2540 (by decide +kernel)) (Block.ok.part holds18_34 0 2860 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add data18_32 (Block.part data18_33 0 1424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_32 (Block.ok.part holds18_33 0 1424 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_30 2596 1367) data18_31)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 2596 1367 (by decide +kernel)) holds18_31)

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_29 1132 2831) (Block.part data18_30 0 2596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 1132 2831 (by decide +kernel)) (Block.ok.part holds18_30 0 2596 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_27 3668 295) (Block.add data18_28 (Block.part data18_29 0 1132)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 3668 295 (by decide +kernel)) (Block.ok.add holds18_28 (Block.ok.part holds18_29 0 1132 (by decide +kernel))))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_26 2246 1718) (Block.part data18_27 0 3668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 2246 1718 (by decide +kernel)) (Block.ok.part holds18_27 0 3668 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_25 789 3174) (Block.part data18_26 0 2246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 789 3174 (by decide +kernel)) (Block.ok.part holds18_26 0 2246 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_23 3281 683) (Block.add data18_24 (Block.part data18_25 0 789)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 3281 683 (by decide +kernel)) (Block.ok.add holds18_24 (Block.ok.part holds18_25 0 789 (by decide +kernel))))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_22 1830 2133) (Block.part data18_23 0 3281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 1830 2133 (by decide +kernel)) (Block.ok.part holds18_23 0 3281 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_21 365 3599) (Block.part data18_22 0 1830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 365 3599 (by decide +kernel)) (Block.ok.part holds18_22 0 1830 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_19 3007 957) (Block.add data18_20 (Block.part data18_21 0 365)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 3007 957 (by decide +kernel)) (Block.ok.add holds18_20 (Block.ok.part holds18_21 0 365 (by decide +kernel))))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_18 1732 2231) (Block.part data18_19 0 3007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 1732 2231 (by decide +kernel)) (Block.ok.part holds18_19 0 3007 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_17 387 3576) (Block.part data18_18 0 1732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 387 3576 (by decide +kernel)) (Block.ok.part holds18_18 0 1732 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_15 2886 1077) (Block.add data18_16 (Block.part data18_17 0 387)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 2886 1077 (by decide +kernel)) (Block.ok.add holds18_16 (Block.ok.part holds18_17 0 387 (by decide +kernel))))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_14 1506 2458) (Block.part data18_15 0 2886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 1506 2458 (by decide +kernel)) (Block.ok.part holds18_15 0 2886 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_13 336 3627) (Block.part data18_14 0 1506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 336 3627 (by decide +kernel)) (Block.ok.part holds18_14 0 1506 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 2960 1004) (Block.add data18_12 (Block.part data18_13 0 336)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 2960 1004 (by decide +kernel)) (Block.ok.add holds18_12 (Block.ok.part holds18_13 0 336 (by decide +kernel))))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_10 1723 2240) (Block.part data18_11 0 2960))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 1723 2240 (by decide +kernel)) (Block.ok.part holds18_11 0 2960 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_9 463 3501) (Block.part data18_10 0 1723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 463 3501 (by decide +kernel)) (Block.ok.part holds18_10 0 1723 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 3253 711) (Block.add data18_8 (Block.part data18_9 0 463)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 3253 711 (by decide +kernel)) (Block.ok.add holds18_8 (Block.ok.part holds18_9 0 463 (by decide +kernel))))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 2009 1954) (Block.part data18_7 0 3253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 2009 1954 (by decide +kernel)) (Block.ok.part holds18_7 0 3253 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 722 3241) (Block.part data18_6 0 2009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 722 3241 (by decide +kernel)) (Block.ok.part holds18_6 0 2009 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 3520 443) (Block.add data18_4 (Block.part data18_5 0 722)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3520 443 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 722 (by decide +kernel))))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2296 1668) (Block.part data18_3 0 3520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2296 1668 (by decide +kernel)) (Block.ok.part holds18_3 0 3520 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1055 2908) (Block.part data18_2 0 2296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1055 2908 (by decide +kernel)) (Block.ok.part holds18_2 0 2296 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1055 (by decide +kernel)))

theorem holds16_29 : Block.ok 16 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_39 2701 1269) data17_40)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 2701 1269 (by decide +kernel)) holds17_40)

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_38 1228 2741) (Block.part data17_39 0 2701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 1228 2741 (by decide +kernel)) (Block.ok.part holds17_39 0 2701 (by decide +kernel)))

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_36 3787 182) (Block.add data17_37 (Block.part data17_38 0 1228)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 3787 182 (by decide +kernel)) (Block.ok.add holds17_37 (Block.ok.part holds17_38 0 1228 (by decide +kernel))))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_35 2375 1595) (Block.part data17_36 0 3787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 2375 1595 (by decide +kernel)) (Block.ok.part holds17_36 0 3787 (by decide +kernel)))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_34 947 3022) (Block.part data17_35 0 2375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 947 3022 (by decide +kernel)) (Block.ok.part holds17_35 0 2375 (by decide +kernel)))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_32 3445 525) (Block.add data17_33 (Block.part data17_34 0 947)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 3445 525 (by decide +kernel)) (Block.ok.add holds17_33 (Block.ok.part holds17_34 0 947 (by decide +kernel))))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_31 1978 1991) (Block.part data17_32 0 3445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 1978 1991 (by decide +kernel)) (Block.ok.part holds17_32 0 3445 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_30 461 3509) (Block.part data17_31 0 1978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 461 3509 (by decide +kernel)) (Block.ok.part holds17_31 0 1978 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_28 2934 1036) (Block.add data17_29 (Block.part data17_30 0 461)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 2934 1036 (by decide +kernel)) (Block.ok.add holds17_29 (Block.ok.part holds17_30 0 461 (by decide +kernel))))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_27 1440 2529) (Block.part data17_28 0 2934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 1440 2529 (by decide +kernel)) (Block.ok.part holds17_28 0 2934 (by decide +kernel)))
