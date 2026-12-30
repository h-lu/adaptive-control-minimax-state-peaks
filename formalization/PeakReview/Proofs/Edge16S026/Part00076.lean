module

public import PeakReview.Proofs.Edge16S026.Part00069

/-! Terminal root 16. The kernel checks every transition on 167,826 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 1870 2109) (Block.part data19_4 0 2532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1870 2109 (by decide +kernel)) (Block.ok.part holds19_4 0 2532 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 1120 2859) (Block.part data19_3 0 1870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1120 2859 (by decide +kernel)) (Block.ok.part holds19_3 0 1870 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 603 3376) (Block.part data19_2 0 1120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 603 3376 (by decide +kernel)) (Block.ok.part holds19_2 0 1120 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 603 (by decide +kernel)))

theorem holds17_39 : Block.ok 16 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_50 2630 1344) data18_51)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_50 2630 1344 (by decide +kernel)) holds18_51)

theorem holds17_38 : Block.ok 16 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_49 1130 2844) (Block.part data18_50 0 2630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 1130 2844 (by decide +kernel)) (Block.ok.part holds18_50 0 2630 (by decide +kernel)))

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_47 3607 367) (Block.add data18_48 (Block.part data18_49 0 1130)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_47 3607 367 (by decide +kernel)) (Block.ok.add holds18_48 (Block.ok.part holds18_49 0 1130 (by decide +kernel))))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_46 2262 1712) (Block.part data18_47 0 3607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_46 2262 1712 (by decide +kernel)) (Block.ok.part holds18_47 0 3607 (by decide +kernel)))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_45 726 3247) (Block.part data18_46 0 2262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 726 3247 (by decide +kernel)) (Block.ok.part holds18_46 0 2262 (by decide +kernel)))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_43 3245 729) (Block.add data18_44 (Block.part data18_45 0 726)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 3245 729 (by decide +kernel)) (Block.ok.add holds18_44 (Block.ok.part holds18_45 0 726 (by decide +kernel))))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_42 1739 2234) (Block.part data18_43 0 3245))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 1739 2234 (by decide +kernel)) (Block.ok.part holds18_43 0 3245 (by decide +kernel)))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_41 196 3778) (Block.part data18_42 0 1739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 196 3778 (by decide +kernel)) (Block.ok.part holds18_42 0 1739 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_39 2825 1148) (Block.add data18_40 (Block.part data18_41 0 196)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 2825 1148 (by decide +kernel)) (Block.ok.add holds18_40 (Block.ok.part holds18_41 0 196 (by decide +kernel))))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_38 1529 2445) (Block.part data18_39 0 2825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 1529 2445 (by decide +kernel)) (Block.ok.part holds18_39 0 2825 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_37 145 3829) (Block.part data18_38 0 1529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 145 3829 (by decide +kernel)) (Block.ok.part holds18_38 0 1529 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_35 2849 1125) (Block.add data18_36 (Block.part data18_37 0 145)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 2849 1125 (by decide +kernel)) (Block.ok.add holds18_36 (Block.ok.part holds18_37 0 145 (by decide +kernel))))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_34 1495 2479) (Block.part data18_35 0 2849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 1495 2479 (by decide +kernel)) (Block.ok.part holds18_35 0 2849 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_33 196 3777) (Block.part data18_34 0 1495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 196 3777 (by decide +kernel)) (Block.ok.part holds18_34 0 1495 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_31 2878 1096) (Block.add data18_32 (Block.part data18_33 0 196)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 2878 1096 (by decide +kernel)) (Block.ok.add holds18_32 (Block.ok.part holds18_33 0 196 (by decide +kernel))))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_30 1652 2321) (Block.part data18_31 0 2878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 1652 2321 (by decide +kernel)) (Block.ok.part holds18_31 0 2878 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_29 258 3716) (Block.part data18_30 0 1652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 258 3716 (by decide +kernel)) (Block.ok.part holds18_30 0 1652 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_27 3046 927) (Block.add data18_28 (Block.part data18_29 0 258)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 3046 927 (by decide +kernel)) (Block.ok.add holds18_28 (Block.ok.part holds18_29 0 258 (by decide +kernel))))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_26 1816 2158) (Block.part data18_27 0 3046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 1816 2158 (by decide +kernel)) (Block.ok.part holds18_27 0 3046 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_25 530 3444) (Block.part data18_26 0 1816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 530 3444 (by decide +kernel)) (Block.ok.part holds18_26 0 1816 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_23 3293 681) (Block.add data18_24 (Block.part data18_25 0 530)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 3293 681 (by decide +kernel)) (Block.ok.add holds18_24 (Block.ok.part holds18_25 0 530 (by decide +kernel))))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_22 2249 1725) (Block.part data18_23 0 3293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 2249 1725 (by decide +kernel)) (Block.ok.part holds18_23 0 3293 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_21 1178 2795) (Block.part data18_22 0 2249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 1178 2795 (by decide +kernel)) (Block.ok.part holds18_22 0 2249 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_19 3967 7) (Block.add data18_20 (Block.part data18_21 0 1178)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 3967 7 (by decide +kernel)) (Block.ok.add holds18_20 (Block.ok.part holds18_21 0 1178 (by decide +kernel))))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_18 2838 1135) (Block.part data18_19 0 3967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 2838 1135 (by decide +kernel)) (Block.ok.part holds18_19 0 3967 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_17 1768 2206) (Block.part data18_18 0 2838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 1768 2206 (by decide +kernel)) (Block.ok.part holds18_18 0 2838 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_16 763 3211) (Block.part data18_17 0 1768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 763 3211 (by decide +kernel)) (Block.ok.part holds18_17 0 1768 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_14 3737 237) (Block.add data18_15 (Block.part data18_16 0 763)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3737 237 (by decide +kernel)) (Block.ok.add holds18_15 (Block.ok.part holds18_16 0 763 (by decide +kernel))))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 2655 1319) (Block.part data18_14 0 3737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 2655 1319 (by decide +kernel)) (Block.ok.part holds18_14 0 3737 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 1532 2441) (Block.part data18_13 0 2655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 1532 2441 (by decide +kernel)) (Block.ok.part holds18_13 0 2655 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 559 3415) (Block.part data18_12 0 1532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 559 3415 (by decide +kernel)) (Block.ok.part holds18_12 0 1532 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 3620 353) (Block.add data18_10 (Block.part data18_11 0 559)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3620 353 (by decide +kernel)) (Block.ok.add holds18_10 (Block.ok.part holds18_11 0 559 (by decide +kernel))))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 2717 1257) (Block.part data18_9 0 3620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2717 1257 (by decide +kernel)) (Block.ok.part holds18_9 0 3620 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 1751 2223) (Block.part data18_8 0 2717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1751 2223 (by decide +kernel)) (Block.ok.part holds18_8 0 2717 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 733 3240) (Block.part data18_7 0 1751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 733 3240 (by decide +kernel)) (Block.ok.part holds18_7 0 1751 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 3887 87) (Block.add data18_5 (Block.part data18_6 0 733)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3887 87 (by decide +kernel)) (Block.ok.add holds18_5 (Block.ok.part holds18_6 0 733 (by decide +kernel))))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 3086 887) (Block.part data18_4 0 3887))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3086 887 (by decide +kernel)) (Block.ok.part holds18_4 0 3887 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2093 1881) (Block.part data18_3 0 3086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2093 1881 (by decide +kernel)) (Block.ok.part holds18_3 0 3086 (by decide +kernel)))
