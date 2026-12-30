module

public import PeakReview.Proofs.Edge16S089.Part00062

/-! Terminal root 16. The kernel checks every transition on 168,081 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_46 3175 831) (Block.add data18_47 (Block.part data18_48 0 387)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_46 3175 831 (by decide +kernel)) (Block.ok.add holds18_47 (Block.ok.part holds18_48 0 387 (by decide +kernel))))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_45 1958 2049) (Block.part data18_46 0 3175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 1958 2049 (by decide +kernel)) (Block.ok.part holds18_46 0 3175 (by decide +kernel)))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_44 707 3299) (Block.part data18_45 0 1958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 707 3299 (by decide +kernel)) (Block.ok.part holds18_45 0 1958 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_42 3549 457) (Block.add data18_43 (Block.part data18_44 0 707)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 3549 457 (by decide +kernel)) (Block.ok.add holds18_43 (Block.ok.part holds18_44 0 707 (by decide +kernel))))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_41 2280 1726) (Block.part data18_42 0 3549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 2280 1726 (by decide +kernel)) (Block.ok.part holds18_42 0 3549 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_40 951 3056) (Block.part data18_41 0 2280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 951 3056 (by decide +kernel)) (Block.ok.part holds18_41 0 2280 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_38 3603 404) (Block.add data18_39 (Block.part data18_40 0 951)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 3603 404 (by decide +kernel)) (Block.ok.add holds18_39 (Block.ok.part holds18_40 0 951 (by decide +kernel))))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_37 2315 1691) (Block.part data18_38 0 3603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 2315 1691 (by decide +kernel)) (Block.ok.part holds18_38 0 3603 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_36 1006 3000) (Block.part data18_37 0 2315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 1006 3000 (by decide +kernel)) (Block.ok.part holds18_37 0 2315 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_34 3592 414) (Block.add data18_35 (Block.part data18_36 0 1006)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 3592 414 (by decide +kernel)) (Block.ok.add holds18_35 (Block.ok.part holds18_36 0 1006 (by decide +kernel))))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_33 2193 1814) (Block.part data18_34 0 3592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 2193 1814 (by decide +kernel)) (Block.ok.part holds18_34 0 3592 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_32 816 3190) (Block.part data18_33 0 2193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 816 3190 (by decide +kernel)) (Block.ok.part holds18_33 0 2193 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_30 3447 559) (Block.add data18_31 (Block.part data18_32 0 816)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 3447 559 (by decide +kernel)) (Block.ok.add holds18_31 (Block.ok.part holds18_32 0 816 (by decide +kernel))))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_29 2107 1899) (Block.part data18_30 0 3447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 2107 1899 (by decide +kernel)) (Block.ok.part holds18_30 0 3447 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_28 745 3262) (Block.part data18_29 0 2107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 745 3262 (by decide +kernel)) (Block.ok.part holds18_29 0 2107 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_26 3398 609) (Block.add data18_27 (Block.part data18_28 0 745)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 3398 609 (by decide +kernel)) (Block.ok.add holds18_27 (Block.ok.part holds18_28 0 745 (by decide +kernel))))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_25 2112 1894) (Block.part data18_26 0 3398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 2112 1894 (by decide +kernel)) (Block.ok.part holds18_26 0 3398 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_24 894 3112) (Block.part data18_25 0 2112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 894 3112 (by decide +kernel)) (Block.ok.part holds18_25 0 2112 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_22 3693 313) (Block.add data18_23 (Block.part data18_24 0 894)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 3693 313 (by decide +kernel)) (Block.ok.add holds18_23 (Block.ok.part holds18_24 0 894 (by decide +kernel))))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_21 2583 1424) (Block.part data18_22 0 3693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 2583 1424 (by decide +kernel)) (Block.ok.part holds18_22 0 3693 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_20 1378 2628) (Block.part data18_21 0 2583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 1378 2628 (by decide +kernel)) (Block.ok.part holds18_21 0 2583 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_19 135 3872) (Block.part data18_20 0 1378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 135 3872 (by decide +kernel)) (Block.ok.part holds18_20 0 1378 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_17 2941 1065) (Block.add data18_18 (Block.part data18_19 0 135)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2941 1065 (by decide +kernel)) (Block.ok.add holds18_18 (Block.ok.part holds18_19 0 135 (by decide +kernel))))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_16 1754 2253) (Block.part data18_17 0 2941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 1754 2253 (by decide +kernel)) (Block.ok.part holds18_17 0 2941 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_15 674 3332) (Block.part data18_16 0 1754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 674 3332 (by decide +kernel)) (Block.ok.part holds18_16 0 1754 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 3654 352) (Block.add data18_14 (Block.part data18_15 0 674)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3654 352 (by decide +kernel)) (Block.ok.add holds18_14 (Block.ok.part holds18_15 0 674 (by decide +kernel))))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 2577 1429) (Block.part data18_13 0 3654))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2577 1429 (by decide +kernel)) (Block.ok.part holds18_13 0 3654 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 1561 2446) (Block.part data18_12 0 2577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 1561 2446 (by decide +kernel)) (Block.ok.part holds18_12 0 2577 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_10 602 3404) (Block.part data18_11 0 1561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 602 3404 (by decide +kernel)) (Block.ok.part holds18_11 0 1561 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 3689 317) (Block.add data18_9 (Block.part data18_10 0 602)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 3689 317 (by decide +kernel)) (Block.ok.add holds18_9 (Block.ok.part holds18_10 0 602 (by decide +kernel))))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 2679 1328) (Block.part data18_8 0 3689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2679 1328 (by decide +kernel)) (Block.ok.part holds18_8 0 3689 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 1533 2473) (Block.part data18_7 0 2679))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1533 2473 (by decide +kernel)) (Block.ok.part holds18_7 0 2679 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 301 3705) (Block.part data18_6 0 1533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 301 3705 (by decide +kernel)) (Block.ok.part holds18_6 0 1533 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 3226 780) (Block.add data18_4 (Block.part data18_5 0 301)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3226 780 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 301 (by decide +kernel))))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2200 1807) (Block.part data18_3 0 3226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2200 1807 (by decide +kernel)) (Block.ok.part holds18_3 0 3226 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1072 2934) (Block.part data18_2 0 2200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1072 2934 (by decide +kernel)) (Block.ok.part holds18_2 0 2200 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1072 (by decide +kernel)))

theorem holds16_40 : Block.ok 16 data16_40 :=
  Block.pass (b := (Block.add (Block.part data17_53 2489 1515) data17_54)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_53 2489 1515 (by decide +kernel)) holds17_54)

theorem holds16_39 : Block.ok 16 data16_39 :=
  Block.pass (b := (Block.add (Block.part data17_52 843 3161) (Block.part data17_53 0 2489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_52 843 3161 (by decide +kernel)) (Block.ok.part holds17_53 0 2489 (by decide +kernel)))

theorem holds16_38 : Block.ok 16 data16_38 :=
  Block.pass (b := (Block.add (Block.part data17_50 3219 785) (Block.add data17_51 (Block.part data17_52 0 843)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_50 3219 785 (by decide +kernel)) (Block.ok.add holds17_51 (Block.ok.part holds17_52 0 843 (by decide +kernel))))

theorem holds16_37 : Block.ok 16 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_49 1720 2284) (Block.part data17_50 0 3219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_49 1720 2284 (by decide +kernel)) (Block.ok.part holds17_50 0 3219 (by decide +kernel)))

theorem holds16_36 : Block.ok 16 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_48 151 3853) (Block.part data17_49 0 1720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_48 151 3853 (by decide +kernel)) (Block.ok.part holds17_49 0 1720 (by decide +kernel)))
