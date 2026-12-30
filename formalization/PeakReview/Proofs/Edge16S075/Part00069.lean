module

public import PeakReview.Proofs.Edge16S075.Part00062

/-! Terminal root 16. The kernel checks every transition on 167,168 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 1684 2330) (Block.part data19_5 0 2085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1684 2330 (by decide +kernel)) (Block.ok.part holds19_5 0 2085 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 1371 2643) (Block.part data19_4 0 1684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1371 2643 (by decide +kernel)) (Block.ok.part holds19_4 0 1684 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 1048 2966) (Block.part data19_3 0 1371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1048 2966 (by decide +kernel)) (Block.ok.part holds19_3 0 1371 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 594 3420) (Block.part data19_2 0 1048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 594 3420 (by decide +kernel)) (Block.ok.part holds19_2 0 1048 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 594 (by decide +kernel)))

theorem holds17_47 : Block.ok 16 data17_47 :=
  Block.pass (b := (Block.add (Block.part data18_58 2780 1232) data18_59)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_58 2780 1232 (by decide +kernel)) holds18_59)

theorem holds17_46 : Block.ok 16 data17_46 :=
  Block.pass (b := (Block.add (Block.part data18_57 1459 2553) (Block.part data18_58 0 2780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_57 1459 2553 (by decide +kernel)) (Block.ok.part holds18_58 0 2780 (by decide +kernel)))

theorem holds17_45 : Block.ok 16 data17_45 :=
  Block.pass (b := (Block.add (Block.part data18_56 177 3835) (Block.part data18_57 0 1459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_56 177 3835 (by decide +kernel)) (Block.ok.part holds18_57 0 1459 (by decide +kernel)))

theorem holds17_44 : Block.ok 16 data17_44 :=
  Block.pass (b := (Block.add (Block.part data18_54 2895 1117) (Block.add data18_55 (Block.part data18_56 0 177)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_54 2895 1117 (by decide +kernel)) (Block.ok.add holds18_55 (Block.ok.part holds18_56 0 177 (by decide +kernel))))

theorem holds17_43 : Block.ok 16 data17_43 :=
  Block.pass (b := (Block.add (Block.part data18_53 1567 2445) (Block.part data18_54 0 2895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_53 1567 2445 (by decide +kernel)) (Block.ok.part holds18_54 0 2895 (by decide +kernel)))

theorem holds17_42 : Block.ok 16 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_52 240 3771) (Block.part data18_53 0 1567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_52 240 3771 (by decide +kernel)) (Block.ok.part holds18_53 0 1567 (by decide +kernel)))

theorem holds17_41 : Block.ok 16 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_50 2871 1141) (Block.add data18_51 (Block.part data18_52 0 240)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_50 2871 1141 (by decide +kernel)) (Block.ok.add holds18_51 (Block.ok.part holds18_52 0 240 (by decide +kernel))))

theorem holds17_40 : Block.ok 16 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_49 1539 2473) (Block.part data18_50 0 2871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 1539 2473 (by decide +kernel)) (Block.ok.part holds18_50 0 2871 (by decide +kernel)))

theorem holds17_39 : Block.ok 16 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_48 370 3642) (Block.part data18_49 0 1539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 370 3642 (by decide +kernel)) (Block.ok.part holds18_49 0 1539 (by decide +kernel)))

theorem holds17_38 : Block.ok 16 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_46 3166 846) (Block.add data18_47 (Block.part data18_48 0 370)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_46 3166 846 (by decide +kernel)) (Block.ok.add holds18_47 (Block.ok.part holds18_48 0 370 (by decide +kernel))))

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_45 1960 2051) (Block.part data18_46 0 3166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 1960 2051 (by decide +kernel)) (Block.ok.part holds18_46 0 3166 (by decide +kernel)))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_44 786 3226) (Block.part data18_45 0 1960))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 786 3226 (by decide +kernel)) (Block.ok.part holds18_45 0 1960 (by decide +kernel)))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_42 3679 333) (Block.add data18_43 (Block.part data18_44 0 786)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 3679 333 (by decide +kernel)) (Block.ok.add holds18_43 (Block.ok.part holds18_44 0 786 (by decide +kernel))))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_41 2654 1358) (Block.part data18_42 0 3679))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 2654 1358 (by decide +kernel)) (Block.ok.part holds18_42 0 3679 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_40 1615 2397) (Block.part data18_41 0 2654))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 1615 2397 (by decide +kernel)) (Block.ok.part holds18_41 0 2654 (by decide +kernel)))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_39 429 3583) (Block.part data18_40 0 1615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 429 3583 (by decide +kernel)) (Block.ok.part holds18_40 0 1615 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_37 3351 660) (Block.add data18_38 (Block.part data18_39 0 429)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 3351 660 (by decide +kernel)) (Block.ok.add holds18_38 (Block.ok.part holds18_39 0 429 (by decide +kernel))))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_36 2236 1776) (Block.part data18_37 0 3351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 2236 1776 (by decide +kernel)) (Block.ok.part holds18_37 0 3351 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_35 1184 2828) (Block.part data18_36 0 2236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 1184 2828 (by decide +kernel)) (Block.ok.part holds18_36 0 2236 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_34 284 3728) (Block.part data18_35 0 1184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 284 3728 (by decide +kernel)) (Block.ok.part holds18_35 0 1184 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_32 3356 656) (Block.add data18_33 (Block.part data18_34 0 284)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 3356 656 (by decide +kernel)) (Block.ok.add holds18_33 (Block.ok.part holds18_34 0 284 (by decide +kernel))))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_31 2402 1610) (Block.part data18_32 0 3356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 2402 1610 (by decide +kernel)) (Block.ok.part holds18_32 0 3356 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_30 1502 2509) (Block.part data18_31 0 2402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 1502 2509 (by decide +kernel)) (Block.ok.part holds18_31 0 2402 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_29 554 3458) (Block.part data18_30 0 1502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 554 3458 (by decide +kernel)) (Block.ok.part holds18_30 0 1502 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_27 3729 283) (Block.add data18_28 (Block.part data18_29 0 554)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 3729 283 (by decide +kernel)) (Block.ok.add holds18_28 (Block.ok.part holds18_29 0 554 (by decide +kernel))))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_26 2785 1227) (Block.part data18_27 0 3729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 2785 1227 (by decide +kernel)) (Block.ok.part holds18_27 0 3729 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_25 1870 2142) (Block.part data18_26 0 2785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 1870 2142 (by decide +kernel)) (Block.ok.part holds18_26 0 2785 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_24 988 3024) (Block.part data18_25 0 1870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 988 3024 (by decide +kernel)) (Block.ok.part holds18_25 0 1870 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_23 240 3772) (Block.part data18_24 0 988))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 240 3772 (by decide +kernel)) (Block.ok.part holds18_24 0 988 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_21 3398 614) (Block.add data18_22 (Block.part data18_23 0 240)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 3398 614 (by decide +kernel)) (Block.ok.add holds18_22 (Block.ok.part holds18_23 0 240 (by decide +kernel))))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_20 2551 1461) (Block.part data18_21 0 3398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 2551 1461 (by decide +kernel)) (Block.ok.part holds18_21 0 3398 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_19 1685 2327) (Block.part data18_20 0 2551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 1685 2327 (by decide +kernel)) (Block.ok.part holds18_20 0 2551 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_18 890 3122) (Block.part data18_19 0 1685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 890 3122 (by decide +kernel)) (Block.ok.part holds18_19 0 1685 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_16 3985 27) (Block.add data18_17 (Block.part data18_18 0 890)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 3985 27 (by decide +kernel)) (Block.ok.add holds18_17 (Block.ok.part holds18_18 0 890 (by decide +kernel))))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_15 3120 891) (Block.part data18_16 0 3985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 3120 891 (by decide +kernel)) (Block.ok.part holds18_16 0 3985 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_14 2374 1638) (Block.part data18_15 0 3120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 2374 1638 (by decide +kernel)) (Block.ok.part holds18_15 0 3120 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 1866 2146) (Block.part data18_14 0 2374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 1866 2146 (by decide +kernel)) (Block.ok.part holds18_14 0 2374 (by decide +kernel)))
