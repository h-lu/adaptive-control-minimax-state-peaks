module

public import PeakReview.Proofs.Edge16S048.Part00048

/-! Terminal root 16. The kernel checks every transition on 166,780 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S048
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_20 2501 1465) (Block.part data21_21 0 1760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 2501 1465 (by decide +kernel)) (Block.ok.part holds21_21 0 1760 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_19 3375 590) (Block.part data21_20 0 2501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 3375 590 (by decide +kernel)) (Block.ok.part holds21_20 0 2501 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.part data21_19 252 3123)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_19 252 3123 (by decide +kernel))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_18 1186 2780) (Block.part data21_19 0 252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 1186 2780 (by decide +kernel)) (Block.ok.part holds21_19 0 252 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_17 2018 1947) (Block.part data21_18 0 1186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 2018 1947 (by decide +kernel)) (Block.ok.part holds21_18 0 1186 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_16 3047 919) (Block.part data21_17 0 2018))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 3047 919 (by decide +kernel)) (Block.ok.part holds21_17 0 2018 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.part data21_16 212 2835)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_16 212 2835 (by decide +kernel))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_15 1135 2830) (Block.part data21_16 0 212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 1135 2830 (by decide +kernel)) (Block.ok.part holds21_16 0 212 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_14 2013 1952) (Block.part data21_15 0 1135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 2013 1952 (by decide +kernel)) (Block.ok.part holds21_15 0 1135 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_13 3014 952) (Block.part data21_14 0 2013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 3014 952 (by decide +kernel)) (Block.ok.part holds21_14 0 2013 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_12 3859 106) (Block.part data21_13 0 3014))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3859 106 (by decide +kernel)) (Block.ok.part holds21_13 0 3014 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.part data21_12 559 3300)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_12 559 3300 (by decide +kernel))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_11 1309 2657) (Block.part data21_12 0 559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 1309 2657 (by decide +kernel)) (Block.ok.part holds21_12 0 559 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_10 1957 2008) (Block.part data21_11 0 1309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 1957 2008 (by decide +kernel)) (Block.ok.part holds21_11 0 1309 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_9 2361 1605) (Block.part data21_10 0 1957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2361 1605 (by decide +kernel)) (Block.ok.part holds21_10 0 1957 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_8 2917 1048) (Block.part data21_9 0 2361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 2917 1048 (by decide +kernel)) (Block.ok.part holds21_9 0 2361 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_7 3462 503) (Block.part data21_8 0 2917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 3462 503 (by decide +kernel)) (Block.ok.part holds21_8 0 2917 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.part data21_7 94 3368)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_7 94 3368 (by decide +kernel))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 793 3173) (Block.part data21_7 0 94))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 793 3173 (by decide +kernel)) (Block.ok.part holds21_7 0 94 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 1475 2490) (Block.part data21_6 0 793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 1475 2490 (by decide +kernel)) (Block.ok.part holds21_6 0 793 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 1985 1981) (Block.part data21_5 0 1475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1985 1981 (by decide +kernel)) (Block.ok.part holds21_5 0 1475 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 2394 1571) (Block.part data21_4 0 1985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2394 1571 (by decide +kernel)) (Block.ok.part holds21_4 0 1985 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 2922 1044) (Block.part data21_3 0 2394))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2922 1044 (by decide +kernel)) (Block.ok.part holds21_3 0 2394 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 3428 537) (Block.part data21_2 0 2922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3428 537 (by decide +kernel)) (Block.ok.part holds21_2 0 2922 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3834 131) (Block.part data21_1 0 3428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3834 131 (by decide +kernel)) (Block.ok.part holds21_1 0 3428 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3834)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3834 (by decide +kernel))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.part data20_44 700 3243)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_44 700 3243 (by decide +kernel))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_43 1280 2663) (Block.part data20_44 0 700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 1280 2663 (by decide +kernel)) (Block.ok.part holds20_44 0 700 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_42 1888 2055) (Block.part data20_43 0 1280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 1888 2055 (by decide +kernel)) (Block.ok.part holds20_43 0 1280 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_41 2306 1637) (Block.part data20_42 0 1888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 2306 1637 (by decide +kernel)) (Block.ok.part holds20_42 0 1888 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_40 2635 1308) (Block.part data20_41 0 2306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 2635 1308 (by decide +kernel)) (Block.ok.part holds20_41 0 2306 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_39 3050 893) (Block.part data20_40 0 2635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 3050 893 (by decide +kernel)) (Block.ok.part holds20_40 0 2635 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_38 3127 816) (Block.part data20_39 0 3050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 3127 816 (by decide +kernel)) (Block.ok.part holds20_39 0 3050 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_37 3190 753) (Block.part data20_38 0 3127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 3190 753 (by decide +kernel)) (Block.ok.part holds20_38 0 3127 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_36 3226 717) (Block.part data20_37 0 3190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 3226 717 (by decide +kernel)) (Block.ok.part holds20_37 0 3190 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_35 3326 617) (Block.part data20_36 0 3226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 3326 617 (by decide +kernel)) (Block.ok.part holds20_36 0 3226 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_34 3500 443) (Block.part data20_35 0 3326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 3500 443 (by decide +kernel)) (Block.ok.part holds20_35 0 3326 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_33 3689 254) (Block.part data20_34 0 3500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 3689 254 (by decide +kernel)) (Block.ok.part holds20_34 0 3500 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_32 3925 18) (Block.part data20_33 0 3689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 3925 18 (by decide +kernel)) (Block.ok.part holds20_33 0 3689 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_31 3942 1) (Block.part data20_32 0 3925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 3942 1 (by decide +kernel)) (Block.ok.part holds20_32 0 3925 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.part data20_31 139 3803)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_31 139 3803 (by decide +kernel))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_30 343 3600) (Block.part data20_31 0 139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 343 3600 (by decide +kernel)) (Block.ok.part holds20_31 0 139 (by decide +kernel)))
