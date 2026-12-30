module

public import PeakReview.Proofs.Edge20S017.Part00034

/-! Terminal root 20. The kernel checks every transition on 167,247 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_23 : Block.ok 20 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_22 3247 745) (Block.part data19_23 0 3124))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 3247 745 (by decide +kernel)) (Block.ok.part holds19_23 0 3124 (by decide +kernel)))

theorem holds18_22 : Block.ok 20 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_21 3388 604) (Block.part data19_22 0 3247))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 3388 604 (by decide +kernel)) (Block.ok.part holds19_22 0 3247 (by decide +kernel)))

theorem holds18_21 : Block.ok 20 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_20 3139 853) (Block.part data19_21 0 3388))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 3139 853 (by decide +kernel)) (Block.ok.part holds19_21 0 3388 (by decide +kernel)))

theorem holds18_20 : Block.ok 20 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_19 2889 1104) (Block.part data19_20 0 3139))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 2889 1104 (by decide +kernel)) (Block.ok.part holds19_20 0 3139 (by decide +kernel)))

theorem holds18_19 : Block.ok 20 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_18 2657 1335) (Block.part data19_19 0 2889))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 2657 1335 (by decide +kernel)) (Block.ok.part holds19_19 0 2889 (by decide +kernel)))

theorem holds18_18 : Block.ok 20 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_17 2563 1429) (Block.part data19_18 0 2657))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 2563 1429 (by decide +kernel)) (Block.ok.part holds19_18 0 2657 (by decide +kernel)))

theorem holds18_17 : Block.ok 20 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_16 2542 1450) (Block.part data19_17 0 2563))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 2542 1450 (by decide +kernel)) (Block.ok.part holds19_17 0 2563 (by decide +kernel)))

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_15 2623 1369) (Block.part data19_16 0 2542))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 2623 1369 (by decide +kernel)) (Block.ok.part holds19_16 0 2542 (by decide +kernel)))

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_14 2703 1290) (Block.part data19_15 0 2623))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2703 1290 (by decide +kernel)) (Block.ok.part holds19_15 0 2623 (by decide +kernel)))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_13 2796 1196) (Block.part data19_14 0 2703))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 2796 1196 (by decide +kernel)) (Block.ok.part holds19_14 0 2703 (by decide +kernel)))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_12 2922 1070) (Block.part data19_13 0 2796))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 2922 1070 (by decide +kernel)) (Block.ok.part holds19_13 0 2796 (by decide +kernel)))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_11 3004 988) (Block.part data19_12 0 2922))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 3004 988 (by decide +kernel)) (Block.ok.part holds19_12 0 2922 (by decide +kernel)))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_10 3145 847) (Block.part data19_11 0 3004))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 3145 847 (by decide +kernel)) (Block.ok.part holds19_11 0 3004 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_9 3325 668) (Block.part data19_10 0 3145))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 3325 668 (by decide +kernel)) (Block.ok.part holds19_10 0 3145 (by decide +kernel)))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_8 3471 521) (Block.part data19_9 0 3325))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3471 521 (by decide +kernel)) (Block.ok.part holds19_9 0 3325 (by decide +kernel)))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_7 3773 219) (Block.part data19_8 0 3471))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3773 219 (by decide +kernel)) (Block.ok.part holds19_8 0 3471 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_6 3945 47) (Block.part data19_7 0 3773))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3945 47 (by decide +kernel)) (Block.ok.part holds19_7 0 3773 (by decide +kernel)))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_5 3958 34) (Block.part data19_6 0 3945))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3958 34 (by decide +kernel)) (Block.ok.part holds19_6 0 3945 (by decide +kernel)))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 3904 89) (Block.part data19_5 0 3958))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3904 89 (by decide +kernel)) (Block.ok.part holds19_5 0 3958 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 3833 159) (Block.part data19_4 0 3904))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3833 159 (by decide +kernel)) (Block.ok.part holds19_4 0 3904 (by decide +kernel)))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 3766 226) (Block.part data19_3 0 3833))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3766 226 (by decide +kernel)) (Block.ok.part holds19_3 0 3833 (by decide +kernel)))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 3795 197) (Block.part data19_2 0 3766))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3795 197 (by decide +kernel)) (Block.ok.part holds19_2 0 3766 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3739 253) (Block.part data19_1 0 3795))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3739 253 (by decide +kernel)) (Block.ok.part holds19_1 0 3795 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3739)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3739 (by decide +kernel))

theorem holds17_57 : Block.ok 20 data17_57 :=
  Block.pass (b := (Block.part data18_58 576 3414)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_58 576 3414 (by decide +kernel))

theorem holds17_56 : Block.ok 20 data17_56 :=
  Block.pass (b := (Block.add (Block.part data18_57 1228 2761) (Block.part data18_58 0 576))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_57 1228 2761 (by decide +kernel)) (Block.ok.part holds18_58 0 576 (by decide +kernel)))

theorem holds17_55 : Block.ok 20 data17_55 :=
  Block.pass (b := (Block.add (Block.part data18_56 1623 2366) (Block.part data18_57 0 1228))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_56 1623 2366 (by decide +kernel)) (Block.ok.part holds18_57 0 1228 (by decide +kernel)))

theorem holds17_54 : Block.ok 20 data17_54 :=
  Block.pass (b := (Block.add (Block.part data18_55 2212 1778) (Block.part data18_56 0 1623))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_55 2212 1778 (by decide +kernel)) (Block.ok.part holds18_56 0 1623 (by decide +kernel)))

theorem holds17_53 : Block.ok 20 data17_53 :=
  Block.pass (b := (Block.add (Block.part data18_54 2667 1322) (Block.part data18_55 0 2212))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_54 2667 1322 (by decide +kernel)) (Block.ok.part holds18_55 0 2212 (by decide +kernel)))

theorem holds17_52 : Block.ok 20 data17_52 :=
  Block.pass (b := (Block.add (Block.part data18_53 3062 927) (Block.part data18_54 0 2667))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_53 3062 927 (by decide +kernel)) (Block.ok.part holds18_54 0 2667 (by decide +kernel)))

theorem holds17_51 : Block.ok 20 data17_51 :=
  Block.pass (b := (Block.add (Block.part data18_52 3376 614) (Block.part data18_53 0 3062))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_52 3376 614 (by decide +kernel)) (Block.ok.part holds18_53 0 3062 (by decide +kernel)))

theorem holds17_50 : Block.ok 20 data17_50 :=
  Block.pass (b := (Block.add (Block.part data18_51 3602 387) (Block.part data18_52 0 3376))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_51 3602 387 (by decide +kernel)) (Block.ok.part holds18_52 0 3376 (by decide +kernel)))

theorem holds17_49 : Block.ok 20 data17_49 :=
  Block.pass (b := (Block.add (Block.part data18_50 3941 48) (Block.part data18_51 0 3602))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_50 3941 48 (by decide +kernel)) (Block.ok.part holds18_51 0 3602 (by decide +kernel)))

theorem holds17_48 : Block.ok 20 data17_48 :=
  Block.pass (b := (Block.part data18_50 226 3715)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_50 226 3715 (by decide +kernel))

theorem holds17_47 : Block.ok 20 data17_47 :=
  Block.pass (b := (Block.add (Block.part data18_49 566 3424) (Block.part data18_50 0 226))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 566 3424 (by decide +kernel)) (Block.ok.part holds18_50 0 226 (by decide +kernel)))

theorem holds17_46 : Block.ok 20 data17_46 :=
  Block.pass (b := (Block.add (Block.part data18_48 819 3170) (Block.part data18_49 0 566))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 819 3170 (by decide +kernel)) (Block.ok.part holds18_49 0 566 (by decide +kernel)))

theorem holds17_45 : Block.ok 20 data17_45 :=
  Block.pass (b := (Block.add (Block.part data18_47 1031 2958) (Block.part data18_48 0 819))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_47 1031 2958 (by decide +kernel)) (Block.ok.part holds18_48 0 819 (by decide +kernel)))

theorem holds17_44 : Block.ok 20 data17_44 :=
  Block.pass (b := (Block.add (Block.part data18_46 1227 2763) (Block.part data18_47 0 1031))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_46 1227 2763 (by decide +kernel)) (Block.ok.part holds18_47 0 1031 (by decide +kernel)))

theorem holds17_43 : Block.ok 20 data17_43 :=
  Block.pass (b := (Block.add (Block.part data18_45 1321 2668) (Block.part data18_46 0 1227))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 1321 2668 (by decide +kernel)) (Block.ok.part holds18_46 0 1227 (by decide +kernel)))

theorem holds17_42 : Block.ok 20 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_44 1350 2639) (Block.part data18_45 0 1321))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 1350 2639 (by decide +kernel)) (Block.ok.part holds18_45 0 1321 (by decide +kernel)))

theorem holds17_41 : Block.ok 20 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_43 1395 2595) (Block.part data18_44 0 1350))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 1395 2595 (by decide +kernel)) (Block.ok.part holds18_44 0 1350 (by decide +kernel)))

theorem holds17_40 : Block.ok 20 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_42 1447 2542) (Block.part data18_43 0 1395))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 1447 2542 (by decide +kernel)) (Block.ok.part holds18_43 0 1395 (by decide +kernel)))
