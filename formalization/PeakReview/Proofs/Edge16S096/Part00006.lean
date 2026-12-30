module

public import PeakReview.Proofs.Edge16S096S000.Part00005
public import PeakReview.Proofs.Edge16S096S001.Part00009
public import PeakReview.Proofs.Edge16S096S002.Part00015
public import PeakReview.Proofs.Edge16S096S003.Part00016
public import PeakReview.Proofs.Edge16S096S004.Part00015
public import PeakReview.Proofs.Edge16S096S005.Part00017
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S096.Data

/-! Terminal root 16. The kernel checks every transition on 168,659 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds23_58 : Block.ok 16 data23_58 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S005.data0_9 2709 1294) Edge16S096S005.data0_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S005.holds0_9 2709 1294 (by decide +kernel)) Edge16S096S005.holds0_10)

theorem holds23_57 : Block.ok 16 data23_57 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S005.data0_8 1414 2590) (Block.part Edge16S096S005.data0_9 0 2709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S005.holds0_8 1414 2590 (by decide +kernel)) (Block.ok.part Edge16S096S005.holds0_9 0 2709 (by decide +kernel)))

theorem holds23_56 : Block.ok 16 data23_56 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S005.data0_7 113 3890) (Block.part Edge16S096S005.data0_8 0 1414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S005.holds0_7 113 3890 (by decide +kernel)) (Block.ok.part Edge16S096S005.holds0_8 0 1414 (by decide +kernel)))

theorem holds23_55 : Block.ok 16 data23_55 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S005.data0_5 2673 1330) (Block.add Edge16S096S005.data0_6 (Block.part Edge16S096S005.data0_7 0 113)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S005.holds0_5 2673 1330 (by decide +kernel)) (Block.ok.add Edge16S096S005.holds0_6 (Block.ok.part Edge16S096S005.holds0_7 0 113 (by decide +kernel))))

theorem holds23_54 : Block.ok 16 data23_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S005.data0_4 1036 2968) (Block.part Edge16S096S005.data0_5 0 2673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S005.holds0_4 1036 2968 (by decide +kernel)) (Block.ok.part Edge16S096S005.holds0_5 0 2673 (by decide +kernel)))

theorem holds23_53 : Block.ok 16 data23_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S005.data0_2 3628 376) (Block.add Edge16S096S005.data0_3 (Block.part Edge16S096S005.data0_4 0 1036)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S005.holds0_2 3628 376 (by decide +kernel)) (Block.ok.add Edge16S096S005.holds0_3 (Block.ok.part Edge16S096S005.holds0_4 0 1036 (by decide +kernel))))

theorem holds23_52 : Block.ok 16 data23_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S005.data0_1 2393 1610) (Block.part Edge16S096S005.data0_2 0 3628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S005.holds0_1 2393 1610 (by decide +kernel)) (Block.ok.part Edge16S096S005.holds0_2 0 3628 (by decide +kernel)))

theorem holds23_51 : Block.ok 16 data23_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S005.data0_0 1004 2999) (Block.part Edge16S096S005.data0_1 0 2393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S005.holds0_0 1004 2999 (by decide +kernel)) (Block.ok.part Edge16S096S005.holds0_1 0 2393 (by decide +kernel)))

theorem holds23_50 : Block.ok 16 data23_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S004.data0_9 3860 143) (Block.add Edge16S096S004.data0_10 (Block.part Edge16S096S005.data0_0 0 1004)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S004.holds0_9 3860 143 (by decide +kernel)) (Block.ok.add Edge16S096S004.holds0_10 (Block.ok.part Edge16S096S005.holds0_0 0 1004 (by decide +kernel))))

theorem holds23_49 : Block.ok 16 data23_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S004.data0_8 2749 1255) (Block.part Edge16S096S004.data0_9 0 3860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S004.holds0_8 2749 1255 (by decide +kernel)) (Block.ok.part Edge16S096S004.holds0_9 0 3860 (by decide +kernel)))

theorem holds23_48 : Block.ok 16 data23_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S004.data0_7 1815 2188) (Block.part Edge16S096S004.data0_8 0 2749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S004.holds0_7 1815 2188 (by decide +kernel)) (Block.ok.part Edge16S096S004.holds0_8 0 2749 (by decide +kernel)))

theorem holds23_47 : Block.ok 16 data23_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S004.data0_6 689 3314) (Block.part Edge16S096S004.data0_7 0 1815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S004.holds0_6 689 3314 (by decide +kernel)) (Block.ok.part Edge16S096S004.holds0_7 0 1815 (by decide +kernel)))

theorem holds23_46 : Block.ok 16 data23_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S004.data0_4 3633 370) (Block.add Edge16S096S004.data0_5 (Block.part Edge16S096S004.data0_6 0 689)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S004.holds0_4 3633 370 (by decide +kernel)) (Block.ok.add Edge16S096S004.holds0_5 (Block.ok.part Edge16S096S004.holds0_6 0 689 (by decide +kernel))))

theorem holds23_45 : Block.ok 16 data23_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S004.data0_3 2433 1570) (Block.part Edge16S096S004.data0_4 0 3633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S004.holds0_3 2433 1570 (by decide +kernel)) (Block.ok.part Edge16S096S004.holds0_4 0 3633 (by decide +kernel)))

theorem holds23_44 : Block.ok 16 data23_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S004.data0_2 1270 2734) (Block.part Edge16S096S004.data0_3 0 2433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S004.holds0_2 1270 2734 (by decide +kernel)) (Block.ok.part Edge16S096S004.holds0_3 0 2433 (by decide +kernel)))

theorem holds23_43 : Block.ok 16 data23_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S004.data0_1 185 3818) (Block.part Edge16S096S004.data0_2 0 1270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S004.holds0_1 185 3818 (by decide +kernel)) (Block.ok.part Edge16S096S004.holds0_2 0 1270 (by decide +kernel)))

theorem holds23_42 : Block.ok 16 data23_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S003.data0_10 3108 896) (Block.add Edge16S096S004.data0_0 (Block.part Edge16S096S004.data0_1 0 185)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S003.holds0_10 3108 896 (by decide +kernel)) (Block.ok.add Edge16S096S004.holds0_0 (Block.ok.part Edge16S096S004.holds0_1 0 185 (by decide +kernel))))

theorem holds23_41 : Block.ok 16 data23_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S003.data0_9 2064 1939) (Block.part Edge16S096S003.data0_10 0 3108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S003.holds0_9 2064 1939 (by decide +kernel)) (Block.ok.part Edge16S096S003.holds0_10 0 3108 (by decide +kernel)))

theorem holds23_40 : Block.ok 16 data23_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S003.data0_8 996 3008) (Block.part Edge16S096S003.data0_9 0 2064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S003.holds0_8 996 3008 (by decide +kernel)) (Block.ok.part Edge16S096S003.holds0_9 0 2064 (by decide +kernel)))

theorem holds23_39 : Block.ok 16 data23_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S003.data0_6 3988 15) (Block.add Edge16S096S003.data0_7 (Block.part Edge16S096S003.data0_8 0 996)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S003.holds0_6 3988 15 (by decide +kernel)) (Block.ok.add Edge16S096S003.holds0_7 (Block.ok.part Edge16S096S003.holds0_8 0 996 (by decide +kernel))))

theorem holds23_38 : Block.ok 16 data23_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S003.data0_5 3045 959) (Block.part Edge16S096S003.data0_6 0 3988))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S003.holds0_5 3045 959 (by decide +kernel)) (Block.ok.part Edge16S096S003.holds0_6 0 3988 (by decide +kernel)))

theorem holds23_37 : Block.ok 16 data23_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S003.data0_4 1939 2064) (Block.part Edge16S096S003.data0_5 0 3045))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S003.holds0_4 1939 2064 (by decide +kernel)) (Block.ok.part Edge16S096S003.holds0_5 0 3045 (by decide +kernel)))

theorem holds23_36 : Block.ok 16 data23_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S003.data0_3 914 3089) (Block.part Edge16S096S003.data0_4 0 1939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S003.holds0_3 914 3089 (by decide +kernel)) (Block.ok.part Edge16S096S003.holds0_4 0 1939 (by decide +kernel)))

theorem holds23_35 : Block.ok 16 data23_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S003.data0_2 3 4001) (Block.part Edge16S096S003.data0_3 0 914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S003.holds0_2 3 4001 (by decide +kernel)) (Block.ok.part Edge16S096S003.holds0_3 0 914 (by decide +kernel)))

theorem holds23_34 : Block.ok 16 data23_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S003.data0_0 2943 1060) (Block.add Edge16S096S003.data0_1 (Block.part Edge16S096S003.data0_2 0 3)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S003.holds0_0 2943 1060 (by decide +kernel)) (Block.ok.add Edge16S096S003.holds0_1 (Block.ok.part Edge16S096S003.holds0_2 0 3 (by decide +kernel))))

theorem holds23_33 : Block.ok 16 data23_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S002.data0_10 2091 1913) (Block.part Edge16S096S003.data0_0 0 2943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S002.holds0_10 2091 1913 (by decide +kernel)) (Block.ok.part Edge16S096S003.holds0_0 0 2943 (by decide +kernel)))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S002.data0_9 1310 2693) (Block.part Edge16S096S002.data0_10 0 2091))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S002.holds0_9 1310 2693 (by decide +kernel)) (Block.ok.part Edge16S096S002.holds0_10 0 2091 (by decide +kernel)))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S002.data0_8 430 3574) (Block.part Edge16S096S002.data0_9 0 1310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S002.holds0_8 430 3574 (by decide +kernel)) (Block.ok.part Edge16S096S002.holds0_9 0 1310 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S002.data0_6 3566 437) (Block.add Edge16S096S002.data0_7 (Block.part Edge16S096S002.data0_8 0 430)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S002.holds0_6 3566 437 (by decide +kernel)) (Block.ok.add Edge16S096S002.holds0_7 (Block.ok.part Edge16S096S002.holds0_8 0 430 (by decide +kernel))))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S002.data0_5 2705 1299) (Block.part Edge16S096S002.data0_6 0 3566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S002.holds0_5 2705 1299 (by decide +kernel)) (Block.ok.part Edge16S096S002.holds0_6 0 3566 (by decide +kernel)))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S002.data0_4 2036 1967) (Block.part Edge16S096S002.data0_5 0 2705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S002.holds0_4 2036 1967 (by decide +kernel)) (Block.ok.part Edge16S096S002.holds0_5 0 2705 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S002.data0_3 1447 2556) (Block.part Edge16S096S002.data0_4 0 2036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S002.holds0_3 1447 2556 (by decide +kernel)) (Block.ok.part Edge16S096S002.holds0_4 0 2036 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S002.data0_2 942 3062) (Block.part Edge16S096S002.data0_3 0 1447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S002.holds0_2 942 3062 (by decide +kernel)) (Block.ok.part Edge16S096S002.holds0_3 0 1447 (by decide +kernel)))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S002.data0_1 255 3748) (Block.part Edge16S096S002.data0_2 0 942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S002.holds0_1 255 3748 (by decide +kernel)) (Block.ok.part Edge16S096S002.holds0_2 0 942 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S001.data0_10 3700 304) (Block.add Edge16S096S002.data0_0 (Block.part Edge16S096S002.data0_1 0 255)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S001.holds0_10 3700 304 (by decide +kernel)) (Block.ok.add Edge16S096S002.holds0_0 (Block.ok.part Edge16S096S002.holds0_1 0 255 (by decide +kernel))))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S001.data0_9 3032 971) (Block.part Edge16S096S001.data0_10 0 3700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S001.holds0_9 3032 971 (by decide +kernel)) (Block.ok.part Edge16S096S001.holds0_10 0 3700 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S001.data0_8 2259 1745) (Block.part Edge16S096S001.data0_9 0 3032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S001.holds0_8 2259 1745 (by decide +kernel)) (Block.ok.part Edge16S096S001.holds0_9 0 3032 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S001.data0_7 1671 2332) (Block.part Edge16S096S001.data0_8 0 2259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S001.holds0_7 1671 2332 (by decide +kernel)) (Block.ok.part Edge16S096S001.holds0_8 0 2259 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S001.data0_6 1335 2668) (Block.part Edge16S096S001.data0_7 0 1671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S001.holds0_6 1335 2668 (by decide +kernel)) (Block.ok.part Edge16S096S001.holds0_7 0 1671 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S001.data0_5 1105 2899) (Block.part Edge16S096S001.data0_6 0 1335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S001.holds0_5 1105 2899 (by decide +kernel)) (Block.ok.part Edge16S096S001.holds0_6 0 1335 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S001.data0_4 834 3169) (Block.part Edge16S096S001.data0_5 0 1105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S001.holds0_4 834 3169 (by decide +kernel)) (Block.ok.part Edge16S096S001.holds0_5 0 1105 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S001.data0_3 670 3333) (Block.part Edge16S096S001.data0_4 0 834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S001.holds0_3 670 3333 (by decide +kernel)) (Block.ok.part Edge16S096S001.holds0_4 0 834 (by decide +kernel)))
