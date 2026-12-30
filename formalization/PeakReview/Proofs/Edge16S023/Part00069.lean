module

public import PeakReview.Proofs.Edge16S023.Part00062

/-! Terminal root 16. The kernel checks every transition on 167,950 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_43 3197 809) (Block.add data19_44 (Block.part data19_45 0 342)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 3197 809 (by decide +kernel)) (Block.ok.add holds19_44 (Block.ok.part holds19_45 0 342 (by decide +kernel))))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_42 1933 2073) (Block.part data19_43 0 3197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 1933 2073 (by decide +kernel)) (Block.ok.part holds19_43 0 3197 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_41 605 3402) (Block.part data19_42 0 1933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 605 3402 (by decide +kernel)) (Block.ok.part holds19_42 0 1933 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_39 3418 588) (Block.add data19_40 (Block.part data19_41 0 605)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 3418 588 (by decide +kernel)) (Block.ok.add holds19_40 (Block.ok.part holds19_41 0 605 (by decide +kernel))))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_38 2205 1801) (Block.part data19_39 0 3418))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 2205 1801 (by decide +kernel)) (Block.ok.part holds19_39 0 3418 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_37 1020 2987) (Block.part data19_38 0 2205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 1020 2987 (by decide +kernel)) (Block.ok.part holds19_38 0 2205 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_36 80 3926) (Block.part data19_37 0 1020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 80 3926 (by decide +kernel)) (Block.ok.part holds19_37 0 1020 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_34 3066 941) (Block.add data19_35 (Block.part data19_36 0 80)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 3066 941 (by decide +kernel)) (Block.ok.add holds19_35 (Block.ok.part holds19_36 0 80 (by decide +kernel))))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_33 2028 1978) (Block.part data19_34 0 3066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 2028 1978 (by decide +kernel)) (Block.ok.part holds19_34 0 3066 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_32 1101 2905) (Block.part data19_33 0 2028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 1101 2905 (by decide +kernel)) (Block.ok.part holds19_33 0 2028 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_31 189 3818) (Block.part data19_32 0 1101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 189 3818 (by decide +kernel)) (Block.ok.part holds19_32 0 1101 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_29 3387 619) (Block.add data19_30 (Block.part data19_31 0 189)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 3387 619 (by decide +kernel)) (Block.ok.add holds19_30 (Block.ok.part holds19_31 0 189 (by decide +kernel))))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_28 2613 1393) (Block.part data19_29 0 3387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 2613 1393 (by decide +kernel)) (Block.ok.part holds19_29 0 3387 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_27 1657 2350) (Block.part data19_28 0 2613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 1657 2350 (by decide +kernel)) (Block.ok.part holds19_28 0 2613 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_26 872 3134) (Block.part data19_27 0 1657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 872 3134 (by decide +kernel)) (Block.ok.part holds19_27 0 1657 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_25 107 3899) (Block.part data19_26 0 872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 107 3899 (by decide +kernel)) (Block.ok.part holds19_26 0 872 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_23 3413 593) (Block.add data19_24 (Block.part data19_25 0 107)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 3413 593 (by decide +kernel)) (Block.ok.add holds19_24 (Block.ok.part holds19_25 0 107 (by decide +kernel))))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_22 2775 1231) (Block.part data19_23 0 3413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 2775 1231 (by decide +kernel)) (Block.ok.part holds19_23 0 3413 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_21 2099 1907) (Block.part data19_22 0 2775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 2099 1907 (by decide +kernel)) (Block.ok.part holds19_22 0 2775 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_20 1280 2727) (Block.part data19_21 0 2099))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 1280 2727 (by decide +kernel)) (Block.ok.part holds19_21 0 2099 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_19 474 3532) (Block.part data19_20 0 1280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 474 3532 (by decide +kernel)) (Block.ok.part holds19_20 0 1280 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_17 3682 325) (Block.add data19_18 (Block.part data19_19 0 474)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 3682 325 (by decide +kernel)) (Block.ok.add holds19_18 (Block.ok.part holds19_19 0 474 (by decide +kernel))))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_16 2924 1082) (Block.part data19_17 0 3682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 2924 1082 (by decide +kernel)) (Block.ok.part holds19_17 0 3682 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_15 2110 1896) (Block.part data19_16 0 2924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 2110 1896 (by decide +kernel)) (Block.ok.part holds19_16 0 2924 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_14 1430 2576) (Block.part data19_15 0 2110))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 1430 2576 (by decide +kernel)) (Block.ok.part holds19_15 0 2110 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_13 613 3394) (Block.part data19_14 0 1430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 613 3394 (by decide +kernel)) (Block.ok.part holds19_14 0 1430 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_11 3983 23) (Block.add data19_12 (Block.part data19_13 0 613)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 3983 23 (by decide +kernel)) (Block.ok.add holds19_12 (Block.ok.part holds19_13 0 613 (by decide +kernel))))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_10 3255 752) (Block.part data19_11 0 3983))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 3255 752 (by decide +kernel)) (Block.ok.part holds19_11 0 3983 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_9 2379 1627) (Block.part data19_10 0 3255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 2379 1627 (by decide +kernel)) (Block.ok.part holds19_10 0 3255 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_8 1448 2558) (Block.part data19_9 0 2379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 1448 2558 (by decide +kernel)) (Block.ok.part holds19_9 0 2379 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_7 643 3363) (Block.part data19_8 0 1448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 643 3363 (by decide +kernel)) (Block.ok.part holds19_8 0 1448 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 3686 320) (Block.add data19_6 (Block.part data19_7 0 643)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3686 320 (by decide +kernel)) (Block.ok.add holds19_6 (Block.ok.part holds19_7 0 643 (by decide +kernel))))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 2851 1155) (Block.part data19_5 0 3686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 2851 1155 (by decide +kernel)) (Block.ok.part holds19_5 0 3686 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 2099 1908) (Block.part data19_4 0 2851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2099 1908 (by decide +kernel)) (Block.ok.part holds19_4 0 2851 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 1348 2658) (Block.part data19_3 0 2099))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1348 2658 (by decide +kernel)) (Block.ok.part holds19_3 0 2099 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 641 3365) (Block.part data19_2 0 1348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 641 3365 (by decide +kernel)) (Block.ok.part holds19_2 0 1348 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 641 (by decide +kernel)))

theorem holds17_42 : Block.ok 16 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_53 2495 1509) data18_54)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_53 2495 1509 (by decide +kernel)) holds18_54)

theorem holds17_41 : Block.ok 16 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_52 989 3014) (Block.part data18_53 0 2495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_52 989 3014 (by decide +kernel)) (Block.ok.part holds18_53 0 2495 (by decide +kernel)))

theorem holds17_40 : Block.ok 16 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_50 3494 509) (Block.add data18_51 (Block.part data18_52 0 989)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_50 3494 509 (by decide +kernel)) (Block.ok.add holds18_51 (Block.ok.part holds18_52 0 989 (by decide +kernel))))

theorem holds17_39 : Block.ok 16 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_49 2074 1930) (Block.part data18_50 0 3494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 2074 1930 (by decide +kernel)) (Block.ok.part holds18_50 0 3494 (by decide +kernel)))

theorem holds17_38 : Block.ok 16 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_48 511 3492) (Block.part data18_49 0 2074))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 511 3492 (by decide +kernel)) (Block.ok.part holds18_49 0 2074 (by decide +kernel)))
