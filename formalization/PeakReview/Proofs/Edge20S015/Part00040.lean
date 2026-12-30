module

public import PeakReview.Proofs.Edge20S015.Part00033

/-! Terminal root 20. The kernel checks every transition on 167,973 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S015
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_22 : Block.ok 20 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_20 2698 1264) (Block.part data18_21 0 2517))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 2698 1264 (by decide +kernel)) (Block.ok.part holds18_21 0 2517 (by decide +kernel)))

theorem holds17_21 : Block.ok 20 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_19 2833 1129) (Block.part data18_20 0 2698))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 2833 1129 (by decide +kernel)) (Block.ok.part holds18_20 0 2698 (by decide +kernel)))

theorem holds17_20 : Block.ok 20 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_18 3028 934) (Block.part data18_19 0 2833))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 3028 934 (by decide +kernel)) (Block.ok.part holds18_19 0 2833 (by decide +kernel)))

theorem holds17_19 : Block.ok 20 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_17 3162 801) (Block.part data18_18 0 3028))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 3162 801 (by decide +kernel)) (Block.ok.part holds18_18 0 3028 (by decide +kernel)))

theorem holds17_18 : Block.ok 20 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_16 3144 818) (Block.part data18_17 0 3162))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 3144 818 (by decide +kernel)) (Block.ok.part holds18_17 0 3162 (by decide +kernel)))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_15 3113 849) (Block.part data18_16 0 3144))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 3113 849 (by decide +kernel)) (Block.ok.part holds18_16 0 3144 (by decide +kernel)))

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_14 3001 961) (Block.part data18_15 0 3113))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3001 961 (by decide +kernel)) (Block.ok.part holds18_15 0 3113 (by decide +kernel)))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_13 3012 950) (Block.part data18_14 0 3001))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3012 950 (by decide +kernel)) (Block.ok.part holds18_14 0 3001 (by decide +kernel)))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_12 3195 767) (Block.part data18_13 0 3012))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 3195 767 (by decide +kernel)) (Block.ok.part holds18_13 0 3012 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_11 3230 733) (Block.part data18_12 0 3195))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 3230 733 (by decide +kernel)) (Block.ok.part holds18_12 0 3195 (by decide +kernel)))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_10 3526 436) (Block.part data18_11 0 3230))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 3526 436 (by decide +kernel)) (Block.ok.part holds18_11 0 3230 (by decide +kernel)))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_9 3843 119) (Block.part data18_10 0 3526))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3843 119 (by decide +kernel)) (Block.ok.part holds18_10 0 3526 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_8 3761 201) (Block.part data18_9 0 3843))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 3761 201 (by decide +kernel)) (Block.ok.part holds18_9 0 3843 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_7 3853 109) (Block.part data18_8 0 3761))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 3853 109 (by decide +kernel)) (Block.ok.part holds18_8 0 3761 (by decide +kernel)))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.part data18_7 166 3687)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_7 166 3687 (by decide +kernel))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 501 3461) (Block.part data18_7 0 166))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 501 3461 (by decide +kernel)) (Block.ok.part holds18_7 0 166 (by decide +kernel)))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 952 3011) (Block.part data18_6 0 501))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 952 3011 (by decide +kernel)) (Block.ok.part holds18_6 0 501 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 1396 2566) (Block.part data18_5 0 952))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 1396 2566 (by decide +kernel)) (Block.ok.part holds18_5 0 952 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 1960 2002) (Block.part data18_4 0 1396))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 1960 2002 (by decide +kernel)) (Block.ok.part holds18_4 0 1396 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 2483 1479) (Block.part data18_3 0 1960))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2483 1479 (by decide +kernel)) (Block.ok.part holds18_3 0 1960 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 2978 984) (Block.part data18_2 0 2483))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 2978 984 (by decide +kernel)) (Block.ok.part holds18_2 0 2483 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3416 546) (Block.part data18_1 0 2978))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3416 546 (by decide +kernel)) (Block.ok.part holds18_1 0 2978 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3416)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3416 (by decide +kernel))

theorem holds16_54 : Block.ok 20 data16_54 :=
  Block.pass (b := (Block.part data17_55 750 3277)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_55 750 3277 (by decide +kernel))

theorem holds16_53 : Block.ok 20 data16_53 :=
  Block.pass (b := (Block.add (Block.part data17_54 1435 2592) (Block.part data17_55 0 750))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_54 1435 2592 (by decide +kernel)) (Block.ok.part holds17_55 0 750 (by decide +kernel)))

theorem holds16_52 : Block.ok 20 data16_52 :=
  Block.pass (b := (Block.add (Block.part data17_53 1994 2033) (Block.part data17_54 0 1435))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_53 1994 2033 (by decide +kernel)) (Block.ok.part holds17_54 0 1435 (by decide +kernel)))

theorem holds16_51 : Block.ok 20 data16_51 :=
  Block.pass (b := (Block.add (Block.part data17_52 2385 1642) (Block.part data17_53 0 1994))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_52 2385 1642 (by decide +kernel)) (Block.ok.part holds17_53 0 1994 (by decide +kernel)))

theorem holds16_50 : Block.ok 20 data16_50 :=
  Block.pass (b := (Block.add (Block.part data17_51 2650 1377) (Block.part data17_52 0 2385))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_51 2650 1377 (by decide +kernel)) (Block.ok.part holds17_52 0 2385 (by decide +kernel)))

theorem holds16_49 : Block.ok 20 data16_49 :=
  Block.pass (b := (Block.add (Block.part data17_50 2854 1173) (Block.part data17_51 0 2650))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_50 2854 1173 (by decide +kernel)) (Block.ok.part holds17_51 0 2650 (by decide +kernel)))

theorem holds16_48 : Block.ok 20 data16_48 :=
  Block.pass (b := (Block.add (Block.part data17_49 3056 971) (Block.part data17_50 0 2854))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_49 3056 971 (by decide +kernel)) (Block.ok.part holds17_50 0 2854 (by decide +kernel)))

theorem holds16_47 : Block.ok 20 data16_47 :=
  Block.pass (b := (Block.add (Block.part data17_48 3164 863) (Block.part data17_49 0 3056))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_48 3164 863 (by decide +kernel)) (Block.ok.part holds17_49 0 3056 (by decide +kernel)))

theorem holds16_46 : Block.ok 20 data16_46 :=
  Block.pass (b := (Block.add (Block.part data17_47 3098 929) (Block.part data17_48 0 3164))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_47 3098 929 (by decide +kernel)) (Block.ok.part holds17_48 0 3164 (by decide +kernel)))

theorem holds16_45 : Block.ok 20 data16_45 :=
  Block.pass (b := (Block.add (Block.part data17_46 2924 1103) (Block.part data17_47 0 3098))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_46 2924 1103 (by decide +kernel)) (Block.ok.part holds17_47 0 3098 (by decide +kernel)))

theorem holds16_44 : Block.ok 20 data16_44 :=
  Block.pass (b := (Block.add (Block.part data17_45 2747 1280) (Block.part data17_46 0 2924))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_45 2747 1280 (by decide +kernel)) (Block.ok.part holds17_46 0 2924 (by decide +kernel)))

theorem holds16_43 : Block.ok 20 data16_43 :=
  Block.pass (b := (Block.add (Block.part data17_44 2679 1348) (Block.part data17_45 0 2747))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_44 2679 1348 (by decide +kernel)) (Block.ok.part holds17_45 0 2747 (by decide +kernel)))

theorem holds16_42 : Block.ok 20 data16_42 :=
  Block.pass (b := (Block.add (Block.part data17_43 2400 1627) (Block.part data17_44 0 2679))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_43 2400 1627 (by decide +kernel)) (Block.ok.part holds17_44 0 2679 (by decide +kernel)))

theorem holds16_41 : Block.ok 20 data16_41 :=
  Block.pass (b := (Block.add (Block.part data17_42 2097 1930) (Block.part data17_43 0 2400))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_42 2097 1930 (by decide +kernel)) (Block.ok.part holds17_43 0 2400 (by decide +kernel)))

theorem holds16_40 : Block.ok 20 data16_40 :=
  Block.pass (b := (Block.add (Block.part data17_41 1749 2278) (Block.part data17_42 0 2097))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_41 1749 2278 (by decide +kernel)) (Block.ok.part holds17_42 0 2097 (by decide +kernel)))

theorem holds16_39 : Block.ok 20 data16_39 :=
  Block.pass (b := (Block.add (Block.part data17_40 1449 2578) (Block.part data17_41 0 1749))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_40 1449 2578 (by decide +kernel)) (Block.ok.part holds17_41 0 1749 (by decide +kernel)))

theorem holds16_38 : Block.ok 20 data16_38 :=
  Block.pass (b := (Block.add (Block.part data17_39 1270 2757) (Block.part data17_40 0 1449))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 1270 2757 (by decide +kernel)) (Block.ok.part holds17_40 0 1449 (by decide +kernel)))

theorem holds16_37 : Block.ok 20 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_38 1133 2894) (Block.part data17_39 0 1270))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 1133 2894 (by decide +kernel)) (Block.ok.part holds17_39 0 1270 (by decide +kernel)))

theorem holds16_36 : Block.ok 20 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_37 894 3132) (Block.part data17_38 0 1133))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 894 3132 (by decide +kernel)) (Block.ok.part holds17_38 0 1133 (by decide +kernel)))
