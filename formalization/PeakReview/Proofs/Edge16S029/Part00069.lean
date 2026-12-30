module

public import PeakReview.Proofs.Edge16S029.Part00062

/-! Terminal root 16. The kernel checks every transition on 168,925 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_35 450 3572) (Block.part data19_36 0 1300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 450 3572 (by decide +kernel)) (Block.ok.part holds19_36 0 1300 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_33 3639 383) (Block.add data19_34 (Block.part data19_35 0 450)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 3639 383 (by decide +kernel)) (Block.ok.add holds19_34 (Block.ok.part holds19_35 0 450 (by decide +kernel))))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_32 2915 1106) (Block.part data19_33 0 3639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 2915 1106 (by decide +kernel)) (Block.ok.part holds19_33 0 3639 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_31 2211 1811) (Block.part data19_32 0 2915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 2211 1811 (by decide +kernel)) (Block.ok.part holds19_32 0 2915 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_30 1518 2504) (Block.part data19_31 0 2211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 1518 2504 (by decide +kernel)) (Block.ok.part holds19_31 0 2211 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_29 794 3227) (Block.part data19_30 0 1518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 794 3227 (by decide +kernel)) (Block.ok.part holds19_30 0 1518 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_28 132 3890) (Block.part data19_29 0 794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 132 3890 (by decide +kernel)) (Block.ok.part holds19_29 0 794 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_26 3538 484) (Block.add data19_27 (Block.part data19_28 0 132)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 3538 484 (by decide +kernel)) (Block.ok.add holds19_27 (Block.ok.part holds19_28 0 132 (by decide +kernel))))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_25 2972 1049) (Block.part data19_26 0 3538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 2972 1049 (by decide +kernel)) (Block.ok.part holds19_26 0 3538 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_24 2372 1650) (Block.part data19_25 0 2972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 2372 1650 (by decide +kernel)) (Block.ok.part holds19_25 0 2972 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_23 1546 2476) (Block.part data19_24 0 2372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 1546 2476 (by decide +kernel)) (Block.ok.part holds19_24 0 2372 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_22 764 3257) (Block.part data19_23 0 1546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 764 3257 (by decide +kernel)) (Block.ok.part holds19_23 0 1546 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_21 164 3858) (Block.part data19_22 0 764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 164 3858 (by decide +kernel)) (Block.ok.part holds19_22 0 764 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_19 3497 525) (Block.add data19_20 (Block.part data19_21 0 164)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 3497 525 (by decide +kernel)) (Block.ok.add holds19_20 (Block.ok.part holds19_21 0 164 (by decide +kernel))))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_18 2790 1231) (Block.part data19_19 0 3497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 2790 1231 (by decide +kernel)) (Block.ok.part holds19_19 0 3497 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_17 2124 1898) (Block.part data19_18 0 2790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 2124 1898 (by decide +kernel)) (Block.ok.part holds19_18 0 2790 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_16 1515 2506) (Block.part data19_17 0 2124))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 1515 2506 (by decide +kernel)) (Block.ok.part holds19_17 0 2124 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_15 832 3190) (Block.part data19_16 0 1515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 832 3190 (by decide +kernel)) (Block.ok.part holds19_16 0 1515 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_14 72 3950) (Block.part data19_15 0 832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 72 3950 (by decide +kernel)) (Block.ok.part holds19_15 0 832 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_12 3351 671) (Block.add data19_13 (Block.part data19_14 0 72)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 3351 671 (by decide +kernel)) (Block.ok.add holds19_13 (Block.ok.part holds19_14 0 72 (by decide +kernel))))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_11 2502 1519) (Block.part data19_12 0 3351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 2502 1519 (by decide +kernel)) (Block.ok.part holds19_12 0 3351 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_10 1947 2075) (Block.part data19_11 0 2502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 1947 2075 (by decide +kernel)) (Block.ok.part holds19_11 0 2502 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_9 1272 2749) (Block.part data19_10 0 1947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 1272 2749 (by decide +kernel)) (Block.ok.part holds19_10 0 1947 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_8 506 3516) (Block.part data19_9 0 1272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 506 3516 (by decide +kernel)) (Block.ok.part holds19_9 0 1272 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 3748 273) (Block.add data19_7 (Block.part data19_8 0 506)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3748 273 (by decide +kernel)) (Block.ok.add holds19_7 (Block.ok.part holds19_8 0 506 (by decide +kernel))))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 2931 1091) (Block.part data19_6 0 3748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 2931 1091 (by decide +kernel)) (Block.ok.part holds19_6 0 3748 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 2282 1739) (Block.part data19_5 0 2931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 2282 1739 (by decide +kernel)) (Block.ok.part holds19_5 0 2931 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 1660 2362) (Block.part data19_4 0 2282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1660 2362 (by decide +kernel)) (Block.ok.part holds19_4 0 2282 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 1096 2925) (Block.part data19_3 0 1660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1096 2925 (by decide +kernel)) (Block.ok.part holds19_3 0 1660 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 472 3550) (Block.part data19_2 0 1096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 472 3550 (by decide +kernel)) (Block.ok.part holds19_2 0 1096 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 472 (by decide +kernel)))

theorem holds17_40 : Block.ok 16 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_50 2914 1110) data18_51)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_50 2914 1110 (by decide +kernel)) holds18_51)

theorem holds17_39 : Block.ok 16 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_49 1810 2214) (Block.part data18_50 0 2914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 1810 2214 (by decide +kernel)) (Block.ok.part holds18_50 0 2914 (by decide +kernel)))

theorem holds17_38 : Block.ok 16 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_48 596 3428) (Block.part data18_49 0 1810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 596 3428 (by decide +kernel)) (Block.ok.part holds18_49 0 1810 (by decide +kernel)))

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_46 3288 736) (Block.add data18_47 (Block.part data18_48 0 596)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_46 3288 736 (by decide +kernel)) (Block.ok.add holds18_47 (Block.ok.part holds18_48 0 596 (by decide +kernel))))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_45 2020 2004) (Block.part data18_46 0 3288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 2020 2004 (by decide +kernel)) (Block.ok.part holds18_46 0 3288 (by decide +kernel)))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_44 739 3285) (Block.part data18_45 0 2020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 739 3285 (by decide +kernel)) (Block.ok.part holds18_45 0 2020 (by decide +kernel)))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_42 3459 565) (Block.add data18_43 (Block.part data18_44 0 739)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 3459 565 (by decide +kernel)) (Block.ok.add holds18_43 (Block.ok.part holds18_44 0 739 (by decide +kernel))))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_41 2230 1794) (Block.part data18_42 0 3459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 2230 1794 (by decide +kernel)) (Block.ok.part holds18_42 0 3459 (by decide +kernel)))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_40 1269 2755) (Block.part data18_41 0 2230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 1269 2755 (by decide +kernel)) (Block.ok.part holds18_41 0 2230 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_39 125 3899) (Block.part data18_40 0 1269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 125 3899 (by decide +kernel)) (Block.ok.part holds18_40 0 1269 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_37 3092 932) (Block.add data18_38 (Block.part data18_39 0 125)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 3092 932 (by decide +kernel)) (Block.ok.add holds18_38 (Block.ok.part holds18_39 0 125 (by decide +kernel))))
