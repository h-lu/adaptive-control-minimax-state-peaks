module

public import PeakReview.Proofs.Edge16S089.Part00069

/-! Terminal root 16. The kernel checks every transition on 167,647 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_35 : Block.ok 16 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_46 2651 1353) (Block.add data17_47 (Block.part data17_48 0 151)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_46 2651 1353 (by decide +kernel)) (Block.ok.add holds17_47 (Block.ok.part holds17_48 0 151 (by decide +kernel))))

theorem holds16_34 : Block.ok 16 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_45 982 3022) (Block.part data17_46 0 2651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_45 982 3022 (by decide +kernel)) (Block.ok.part holds17_46 0 2651 (by decide +kernel)))

theorem holds16_33 : Block.ok 16 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_43 3391 613) (Block.add data17_44 (Block.part data17_45 0 982)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_43 3391 613 (by decide +kernel)) (Block.ok.add holds17_44 (Block.ok.part holds17_45 0 982 (by decide +kernel))))

theorem holds16_32 : Block.ok 16 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_42 1747 2257) (Block.part data17_43 0 3391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_42 1747 2257 (by decide +kernel)) (Block.ok.part holds17_43 0 3391 (by decide +kernel)))

theorem holds16_31 : Block.ok 16 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_41 210 3794) (Block.part data17_42 0 1747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_41 210 3794 (by decide +kernel)) (Block.ok.part holds17_42 0 1747 (by decide +kernel)))

theorem holds16_30 : Block.ok 16 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_39 2635 1369) (Block.add data17_40 (Block.part data17_41 0 210)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 2635 1369 (by decide +kernel)) (Block.ok.add holds17_40 (Block.ok.part holds17_41 0 210 (by decide +kernel))))

theorem holds16_29 : Block.ok 16 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_38 966 3038) (Block.part data17_39 0 2635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 966 3038 (by decide +kernel)) (Block.ok.part holds17_39 0 2635 (by decide +kernel)))

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_36 3399 605) (Block.add data17_37 (Block.part data17_38 0 966)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 3399 605 (by decide +kernel)) (Block.ok.add holds17_37 (Block.ok.part holds17_38 0 966 (by decide +kernel))))

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_35 1882 2122) (Block.part data17_36 0 3399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 1882 2122 (by decide +kernel)) (Block.ok.part holds17_36 0 3399 (by decide +kernel)))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_34 385 3619) (Block.part data17_35 0 1882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 385 3619 (by decide +kernel)) (Block.ok.part holds17_35 0 1882 (by decide +kernel)))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_32 2936 1068) (Block.add data17_33 (Block.part data17_34 0 385)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 2936 1068 (by decide +kernel)) (Block.ok.add holds17_33 (Block.ok.part holds17_34 0 385 (by decide +kernel))))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_31 1535 2469) (Block.part data17_32 0 2936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 1535 2469 (by decide +kernel)) (Block.ok.part holds17_32 0 2936 (by decide +kernel)))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_30 107 3897) (Block.part data17_31 0 1535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 107 3897 (by decide +kernel)) (Block.ok.part holds17_31 0 1535 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_28 2619 1385) (Block.add data17_29 (Block.part data17_30 0 107)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 2619 1385 (by decide +kernel)) (Block.ok.add holds17_29 (Block.ok.part holds17_30 0 107 (by decide +kernel))))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_27 1166 2837) (Block.part data17_28 0 2619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 1166 2837 (by decide +kernel)) (Block.ok.part holds17_28 0 2619 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_25 3728 276) (Block.add data17_26 (Block.part data17_27 0 1166)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 3728 276 (by decide +kernel)) (Block.ok.add holds17_26 (Block.ok.part holds17_27 0 1166 (by decide +kernel))))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_24 2282 1722) (Block.part data17_25 0 3728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 2282 1722 (by decide +kernel)) (Block.ok.part holds17_25 0 3728 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_23 775 3229) (Block.part data17_24 0 2282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 775 3229 (by decide +kernel)) (Block.ok.part holds17_24 0 2282 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_21 3390 614) (Block.add data17_22 (Block.part data17_23 0 775)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 3390 614 (by decide +kernel)) (Block.ok.add holds17_22 (Block.ok.part holds17_23 0 775 (by decide +kernel))))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_20 2054 1950) (Block.part data17_21 0 3390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 2054 1950 (by decide +kernel)) (Block.ok.part holds17_21 0 3390 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 756 3248) (Block.part data17_20 0 2054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 756 3248 (by decide +kernel)) (Block.ok.part holds17_20 0 2054 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_17 3636 368) (Block.add data17_18 (Block.part data17_19 0 756)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 3636 368 (by decide +kernel)) (Block.ok.add holds17_18 (Block.ok.part holds17_19 0 756 (by decide +kernel))))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_16 2426 1578) (Block.part data17_17 0 3636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 2426 1578 (by decide +kernel)) (Block.ok.part holds17_17 0 3636 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 1399 2605) (Block.part data17_16 0 2426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 1399 2605 (by decide +kernel)) (Block.ok.part holds17_16 0 2426 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 57 3947) (Block.part data17_15 0 1399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 57 3947 (by decide +kernel)) (Block.ok.part holds17_15 0 1399 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 3112 892) (Block.add data17_13 (Block.part data17_14 0 57)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3112 892 (by decide +kernel)) (Block.ok.add holds17_13 (Block.ok.part holds17_14 0 57 (by decide +kernel))))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 1878 2126) (Block.part data17_12 0 3112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 1878 2126 (by decide +kernel)) (Block.ok.part holds17_12 0 3112 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 844 3160) (Block.part data17_11 0 1878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 844 3160 (by decide +kernel)) (Block.ok.part holds17_11 0 1878 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 3674 330) (Block.add data17_9 (Block.part data17_10 0 844)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 3674 330 (by decide +kernel)) (Block.ok.add holds17_9 (Block.ok.part holds17_10 0 844 (by decide +kernel))))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 2604 1400) (Block.part data17_8 0 3674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 2604 1400 (by decide +kernel)) (Block.ok.part holds17_8 0 3674 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 1627 2377) (Block.part data17_7 0 2604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1627 2377 (by decide +kernel)) (Block.ok.part holds17_7 0 2604 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 717 3287) (Block.part data17_6 0 1627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 717 3287 (by decide +kernel)) (Block.ok.part holds17_6 0 1627 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3602 402) (Block.add data17_4 (Block.part data17_5 0 717)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3602 402 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 717 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2437 1567) (Block.part data17_3 0 3602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2437 1567 (by decide +kernel)) (Block.ok.part holds17_3 0 3602 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1333 2671) (Block.part data17_2 0 2437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1333 2671 (by decide +kernel)) (Block.ok.part holds17_2 0 2437 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1333 (by decide +kernel)))

theorem holds15_27 : Block.ok 16 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_39 2007 1980) data16_40)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_39 2007 1980 (by decide +kernel)) holds16_40)

theorem holds15_26 : Block.ok 16 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_37 3983 4) (Block.add data16_38 (Block.part data16_39 0 2007)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_37 3983 4 (by decide +kernel)) (Block.ok.add holds16_38 (Block.ok.part holds16_39 0 2007 (by decide +kernel))))

theorem holds15_25 : Block.ok 16 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_36 1984 2003) (Block.part data16_37 0 3983))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_36 1984 2003 (by decide +kernel)) (Block.ok.part holds16_37 0 3983 (by decide +kernel)))

theorem holds15_24 : Block.ok 16 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_35 53 3934) (Block.part data16_36 0 1984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_35 53 3934 (by decide +kernel)) (Block.ok.part holds16_36 0 1984 (by decide +kernel)))

theorem holds15_23 : Block.ok 16 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_33 2010 1977) (Block.add data16_34 (Block.part data16_35 0 53)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_33 2010 1977 (by decide +kernel)) (Block.ok.add holds16_34 (Block.ok.part holds16_35 0 53 (by decide +kernel))))

theorem holds15_22 : Block.ok 16 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_32 33 3954) (Block.part data16_33 0 2010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_32 33 3954 (by decide +kernel)) (Block.ok.part holds16_33 0 2010 (by decide +kernel)))
