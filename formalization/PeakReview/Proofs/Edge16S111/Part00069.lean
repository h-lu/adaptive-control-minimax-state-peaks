module

public import PeakReview.Proofs.Edge16S111.Part00062

/-! Terminal root 16. The kernel checks every transition on 167,849 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S111
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_42 497 3524) (Block.part data19_43 0 1244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 497 3524 (by decide +kernel)) (Block.ok.part holds19_43 0 1244 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_40 3677 344) (Block.add data19_41 (Block.part data19_42 0 497)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 3677 344 (by decide +kernel)) (Block.ok.add holds19_41 (Block.ok.part holds19_42 0 497 (by decide +kernel))))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_39 2879 1142) (Block.part data19_40 0 3677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 2879 1142 (by decide +kernel)) (Block.ok.part holds19_40 0 3677 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_38 2070 1950) (Block.part data19_39 0 2879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 2070 1950 (by decide +kernel)) (Block.ok.part holds19_39 0 2879 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_37 1262 2759) (Block.part data19_38 0 2070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 1262 2759 (by decide +kernel)) (Block.ok.part holds19_38 0 2070 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_36 391 3629) (Block.part data19_37 0 1262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 391 3629 (by decide +kernel)) (Block.ok.part holds19_37 0 1262 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_34 3636 384) (Block.add data19_35 (Block.part data19_36 0 391)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 3636 384 (by decide +kernel)) (Block.ok.add holds19_35 (Block.ok.part holds19_36 0 391 (by decide +kernel))))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_33 2737 1284) (Block.part data19_34 0 3636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 2737 1284 (by decide +kernel)) (Block.ok.part holds19_34 0 3636 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_32 1896 2125) (Block.part data19_33 0 2737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 1896 2125 (by decide +kernel)) (Block.ok.part holds19_33 0 2737 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_31 936 3084) (Block.part data19_32 0 1896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 936 3084 (by decide +kernel)) (Block.ok.part holds19_32 0 1896 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_30 18 4003) (Block.part data19_31 0 936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 18 4003 (by decide +kernel)) (Block.ok.part holds19_31 0 936 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_28 3222 799) (Block.add data19_29 (Block.part data19_30 0 18)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 3222 799 (by decide +kernel)) (Block.ok.add holds19_29 (Block.ok.part holds19_30 0 18 (by decide +kernel))))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_27 2240 1781) (Block.part data19_28 0 3222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 2240 1781 (by decide +kernel)) (Block.ok.part holds19_28 0 3222 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_26 1239 2781) (Block.part data19_27 0 2240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 1239 2781 (by decide +kernel)) (Block.ok.part holds19_27 0 2240 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_25 36 3985) (Block.part data19_26 0 1239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 36 3985 (by decide +kernel)) (Block.ok.part holds19_26 0 1239 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_23 3002 1019) (Block.add data19_24 (Block.part data19_25 0 36)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 3002 1019 (by decide +kernel)) (Block.ok.add holds19_24 (Block.ok.part holds19_25 0 36 (by decide +kernel))))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_22 1940 2081) (Block.part data19_23 0 3002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 1940 2081 (by decide +kernel)) (Block.ok.part holds19_23 0 3002 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_21 780 3240) (Block.part data19_22 0 1940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 780 3240 (by decide +kernel)) (Block.ok.part holds19_22 0 1940 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_19 3658 362) (Block.add data19_20 (Block.part data19_21 0 780)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 3658 362 (by decide +kernel)) (Block.ok.add holds19_20 (Block.ok.part holds19_21 0 780 (by decide +kernel))))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_18 2357 1664) (Block.part data19_19 0 3658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 2357 1664 (by decide +kernel)) (Block.ok.part holds19_19 0 3658 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_17 947 3073) (Block.part data19_18 0 2357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 947 3073 (by decide +kernel)) (Block.ok.part holds19_18 0 2357 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_15 3674 347) (Block.add data19_16 (Block.part data19_17 0 947)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 3674 347 (by decide +kernel)) (Block.ok.add holds19_16 (Block.ok.part holds19_17 0 947 (by decide +kernel))))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_14 2462 1558) (Block.part data19_15 0 3674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2462 1558 (by decide +kernel)) (Block.ok.part holds19_15 0 3674 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_13 1312 2709) (Block.part data19_14 0 2462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 1312 2709 (by decide +kernel)) (Block.ok.part holds19_14 0 2462 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_11 3922 99) (Block.add data19_12 (Block.part data19_13 0 1312)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 3922 99 (by decide +kernel)) (Block.ok.add holds19_12 (Block.ok.part holds19_13 0 1312 (by decide +kernel))))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_10 2709 1312) (Block.part data19_11 0 3922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 2709 1312 (by decide +kernel)) (Block.ok.part holds19_11 0 3922 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_9 1766 2254) (Block.part data19_10 0 2709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 1766 2254 (by decide +kernel)) (Block.ok.part holds19_10 0 2709 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_8 548 3473) (Block.part data19_9 0 1766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 548 3473 (by decide +kernel)) (Block.ok.part holds19_9 0 1766 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_6 3189 832) (Block.add data19_7 (Block.part data19_8 0 548)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3189 832 (by decide +kernel)) (Block.ok.add holds19_7 (Block.ok.part holds19_8 0 548 (by decide +kernel))))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_5 1778 2243) (Block.part data19_6 0 3189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1778 2243 (by decide +kernel)) (Block.ok.part holds19_6 0 3189 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_4 336 3684) (Block.part data19_5 0 1778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 336 3684 (by decide +kernel)) (Block.ok.part holds19_5 0 1778 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 2918 1102) (Block.add data19_3 (Block.part data19_4 0 336)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2918 1102 (by decide +kernel)) (Block.ok.add holds19_3 (Block.ok.part holds19_4 0 336 (by decide +kernel))))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 1536 2485) (Block.part data19_2 0 2918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1536 2485 (by decide +kernel)) (Block.ok.part holds19_2 0 2918 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 1536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 1536 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_39 3467 548) data18_40)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 3467 548 (by decide +kernel)) holds18_40)

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_38 2924 1092) (Block.part data18_39 0 3467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 2924 1092 (by decide +kernel)) (Block.ok.part holds18_39 0 3467 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_37 2394 1621) (Block.part data18_38 0 2924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 2394 1621 (by decide +kernel)) (Block.ok.part holds18_38 0 2924 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_36 1749 2267) (Block.part data18_37 0 2394))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 1749 2267 (by decide +kernel)) (Block.ok.part holds18_37 0 2394 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_35 975 3040) (Block.part data18_36 0 1749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 975 3040 (by decide +kernel)) (Block.ok.part holds18_36 0 1749 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_33 3987 29) (Block.add data18_34 (Block.part data18_35 0 975)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 3987 29 (by decide +kernel)) (Block.ok.add holds18_34 (Block.ok.part holds18_35 0 975 (by decide +kernel))))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_32 2929 1086) (Block.part data18_33 0 3987))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 2929 1086 (by decide +kernel)) (Block.ok.part holds18_33 0 3987 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_31 1871 2145) (Block.part data18_32 0 2929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 1871 2145 (by decide +kernel)) (Block.ok.part holds18_32 0 2929 (by decide +kernel)))
