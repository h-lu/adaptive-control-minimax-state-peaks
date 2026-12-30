module

public import PeakReview.Proofs.Edge16S096.Part00055

/-! Terminal root 16. The kernel checks every transition on 167,516 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 2197 1817) (Block.part data19_8 0 2684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 2197 1817 (by decide +kernel)) (Block.ok.part holds19_8 0 2684 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 1916 2098) (Block.part data19_7 0 2197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 1916 2098 (by decide +kernel)) (Block.ok.part holds19_7 0 2197 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 1602 2412) (Block.part data19_6 0 1916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1602 2412 (by decide +kernel)) (Block.ok.part holds19_6 0 1916 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 1337 2677) (Block.part data19_5 0 1602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1337 2677 (by decide +kernel)) (Block.ok.part holds19_5 0 1602 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 1049 2965) (Block.part data19_4 0 1337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1049 2965 (by decide +kernel)) (Block.ok.part holds19_4 0 1337 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 722 3292) (Block.part data19_3 0 1049))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 722 3292 (by decide +kernel)) (Block.ok.part holds19_3 0 1049 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 420 3594) (Block.part data19_2 0 722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 420 3594 (by decide +kernel)) (Block.ok.part holds19_2 0 722 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 420 (by decide +kernel)))

theorem holds17_41 : Block.ok 16 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_49 3247 749) data18_50)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 3247 749 (by decide +kernel)) holds18_50)

theorem holds17_40 : Block.ok 16 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_48 2442 1554) (Block.part data18_49 0 3247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 2442 1554 (by decide +kernel)) (Block.ok.part holds18_49 0 3247 (by decide +kernel)))

theorem holds17_39 : Block.ok 16 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_47 1610 2387) (Block.part data18_48 0 2442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_47 1610 2387 (by decide +kernel)) (Block.ok.part holds18_48 0 2442 (by decide +kernel)))

theorem holds17_38 : Block.ok 16 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_46 783 3213) (Block.part data18_47 0 1610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_46 783 3213 (by decide +kernel)) (Block.ok.part holds18_47 0 1610 (by decide +kernel)))

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_44 3880 116) (Block.add data18_45 (Block.part data18_46 0 783)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 3880 116 (by decide +kernel)) (Block.ok.add holds18_45 (Block.ok.part holds18_46 0 783 (by decide +kernel))))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_43 2933 1064) (Block.part data18_44 0 3880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 2933 1064 (by decide +kernel)) (Block.ok.part holds18_44 0 3880 (by decide +kernel)))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_42 1975 2021) (Block.part data18_43 0 2933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 1975 2021 (by decide +kernel)) (Block.ok.part holds18_43 0 2933 (by decide +kernel)))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_41 887 3109) (Block.part data18_42 0 1975))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 887 3109 (by decide +kernel)) (Block.ok.part holds18_42 0 1975 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_39 3875 122) (Block.add data18_40 (Block.part data18_41 0 887)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 3875 122 (by decide +kernel)) (Block.ok.add holds18_40 (Block.ok.part holds18_41 0 887 (by decide +kernel))))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_38 2827 1169) (Block.part data18_39 0 3875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 2827 1169 (by decide +kernel)) (Block.ok.part holds18_39 0 3875 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_37 1726 2270) (Block.part data18_38 0 2827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 1726 2270 (by decide +kernel)) (Block.ok.part holds18_38 0 2827 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_36 642 3354) (Block.part data18_37 0 1726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 642 3354 (by decide +kernel)) (Block.ok.part holds18_37 0 1726 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_34 3529 467) (Block.add data18_35 (Block.part data18_36 0 642)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 3529 467 (by decide +kernel)) (Block.ok.add holds18_35 (Block.ok.part holds18_36 0 642 (by decide +kernel))))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_33 2492 1504) (Block.part data18_34 0 3529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 2492 1504 (by decide +kernel)) (Block.ok.part holds18_34 0 3529 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_32 1325 2671) (Block.part data18_33 0 2492))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 1325 2671 (by decide +kernel)) (Block.ok.part holds18_33 0 2492 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_31 125 3872) (Block.part data18_32 0 1325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 125 3872 (by decide +kernel)) (Block.ok.part holds18_32 0 1325 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_29 3010 986) (Block.add data18_30 (Block.part data18_31 0 125)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 3010 986 (by decide +kernel)) (Block.ok.add holds18_30 (Block.ok.part holds18_31 0 125 (by decide +kernel))))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_28 1953 2043) (Block.part data18_29 0 3010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 1953 2043 (by decide +kernel)) (Block.ok.part holds18_29 0 3010 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_27 932 3065) (Block.part data18_28 0 1953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 932 3065 (by decide +kernel)) (Block.ok.part holds18_28 0 1953 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_26 30 3966) (Block.part data18_27 0 932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 30 3966 (by decide +kernel)) (Block.ok.part holds18_27 0 932 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_24 3091 905) (Block.add data18_25 (Block.part data18_26 0 30)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 3091 905 (by decide +kernel)) (Block.ok.add holds18_25 (Block.ok.part holds18_26 0 30 (by decide +kernel))))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_23 2134 1863) (Block.part data18_24 0 3091))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 2134 1863 (by decide +kernel)) (Block.ok.part holds18_24 0 3091 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_22 1197 2799) (Block.part data18_23 0 2134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 1197 2799 (by decide +kernel)) (Block.ok.part holds18_23 0 2134 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_21 197 3799) (Block.part data18_22 0 1197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 197 3799 (by decide +kernel)) (Block.ok.part holds18_22 0 1197 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_19 3417 580) (Block.add data18_20 (Block.part data18_21 0 197)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 3417 580 (by decide +kernel)) (Block.ok.add holds18_20 (Block.ok.part holds18_21 0 197 (by decide +kernel))))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_18 2582 1414) (Block.part data18_19 0 3417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 2582 1414 (by decide +kernel)) (Block.ok.part holds18_19 0 3417 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_17 1691 2305) (Block.part data18_18 0 2582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 1691 2305 (by decide +kernel)) (Block.ok.part holds18_18 0 2582 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_16 695 3301) (Block.part data18_17 0 1691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 695 3301 (by decide +kernel)) (Block.ok.part holds18_17 0 1691 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_14 3756 240) (Block.add data18_15 (Block.part data18_16 0 695)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3756 240 (by decide +kernel)) (Block.ok.add holds18_15 (Block.ok.part holds18_16 0 695 (by decide +kernel))))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_13 3019 977) (Block.part data18_14 0 3756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3019 977 (by decide +kernel)) (Block.ok.part holds18_14 0 3756 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_12 2243 1753) (Block.part data18_13 0 3019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2243 1753 (by decide +kernel)) (Block.ok.part holds18_13 0 3019 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_11 1484 2513) (Block.part data18_12 0 2243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 1484 2513 (by decide +kernel)) (Block.ok.part holds18_12 0 2243 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_10 1001 2995) (Block.part data18_11 0 1484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 1001 2995 (by decide +kernel)) (Block.ok.part holds18_11 0 1484 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 390 3606) (Block.part data18_10 0 1001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 390 3606 (by decide +kernel)) (Block.ok.part holds18_10 0 1001 (by decide +kernel)))
