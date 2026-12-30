module

public import PeakReview.Proofs.Edge16S089.Part00041

/-! Terminal root 16. The kernel checks every transition on 167,742 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_33 2984 1021) (Block.part data20_34 0 3042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 2984 1021 (by decide +kernel)) (Block.ok.part holds20_34 0 3042 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_32 2937 1068) (Block.part data20_33 0 2984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 2937 1068 (by decide +kernel)) (Block.ok.part holds20_33 0 2984 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_31 2888 1118) (Block.part data20_32 0 2937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 2888 1118 (by decide +kernel)) (Block.ok.part holds20_32 0 2937 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_30 2776 1229) (Block.part data20_31 0 2888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 2776 1229 (by decide +kernel)) (Block.ok.part holds20_31 0 2888 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_29 2656 1349) (Block.part data20_30 0 2776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 2656 1349 (by decide +kernel)) (Block.ok.part holds20_30 0 2776 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_28 2713 1292) (Block.part data20_29 0 2656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 2713 1292 (by decide +kernel)) (Block.ok.part holds20_29 0 2656 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_27 2773 1232) (Block.part data20_28 0 2713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 2773 1232 (by decide +kernel)) (Block.ok.part holds20_28 0 2713 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_26 2995 1011) (Block.part data20_27 0 2773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 2995 1011 (by decide +kernel)) (Block.ok.part holds20_27 0 2773 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_25 3125 880) (Block.part data20_26 0 2995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 3125 880 (by decide +kernel)) (Block.ok.part holds20_26 0 2995 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_24 3175 830) (Block.part data20_25 0 3125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 3175 830 (by decide +kernel)) (Block.ok.part holds20_25 0 3125 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_23 3246 759) (Block.part data20_24 0 3175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 3246 759 (by decide +kernel)) (Block.ok.part holds20_24 0 3175 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_22 3389 617) (Block.part data20_23 0 3246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 3389 617 (by decide +kernel)) (Block.ok.part holds20_23 0 3246 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_21 3429 576) (Block.part data20_22 0 3389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 3429 576 (by decide +kernel)) (Block.ok.part holds20_22 0 3389 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_20 3490 515) (Block.part data20_21 0 3429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 3490 515 (by decide +kernel)) (Block.ok.part holds20_21 0 3429 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_19 3689 316) (Block.part data20_20 0 3490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 3689 316 (by decide +kernel)) (Block.ok.part holds20_20 0 3490 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_18 3887 118) (Block.part data20_19 0 3689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 3887 118 (by decide +kernel)) (Block.ok.part holds20_19 0 3689 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.part data20_18 133 3754)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_18 133 3754 (by decide +kernel))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_17 326 3680) (Block.part data20_18 0 133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 326 3680 (by decide +kernel)) (Block.ok.part holds20_18 0 133 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_16 380 3625) (Block.part data20_17 0 326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 380 3625 (by decide +kernel)) (Block.ok.part holds20_17 0 326 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_15 576 3429) (Block.part data20_16 0 380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 576 3429 (by decide +kernel)) (Block.ok.part holds20_16 0 380 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_14 751 3254) (Block.part data20_15 0 576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 751 3254 (by decide +kernel)) (Block.ok.part holds20_15 0 576 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_13 881 3125) (Block.part data20_14 0 751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 881 3125 (by decide +kernel)) (Block.ok.part holds20_14 0 751 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_12 964 3041) (Block.part data20_13 0 881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 964 3041 (by decide +kernel)) (Block.ok.part holds20_13 0 881 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_11 1083 2922) (Block.part data20_12 0 964))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1083 2922 (by decide +kernel)) (Block.ok.part holds20_12 0 964 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_10 1184 2821) (Block.part data20_11 0 1083))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 1184 2821 (by decide +kernel)) (Block.ok.part holds20_11 0 1083 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_9 1312 2693) (Block.part data20_10 0 1184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 1312 2693 (by decide +kernel)) (Block.ok.part holds20_10 0 1184 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_8 1518 2488) (Block.part data20_9 0 1312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1518 2488 (by decide +kernel)) (Block.ok.part holds20_9 0 1312 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_7 1747 2258) (Block.part data20_8 0 1518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1747 2258 (by decide +kernel)) (Block.ok.part holds20_8 0 1518 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 1991 2014) (Block.part data20_7 0 1747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1991 2014 (by decide +kernel)) (Block.ok.part holds20_7 0 1747 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 2222 1783) (Block.part data20_6 0 1991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2222 1783 (by decide +kernel)) (Block.ok.part holds20_6 0 1991 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 2494 1512) (Block.part data20_5 0 2222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 2494 1512 (by decide +kernel)) (Block.ok.part holds20_5 0 2222 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 2925 1080) (Block.part data20_4 0 2494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2925 1080 (by decide +kernel)) (Block.ok.part holds20_4 0 2494 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 3218 787) (Block.part data20_3 0 2925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 3218 787 (by decide +kernel)) (Block.ok.part holds20_3 0 2925 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 3560 445) (Block.part data20_2 0 3218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3560 445 (by decide +kernel)) (Block.ok.part holds20_2 0 3218 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3780 225) (Block.part data20_1 0 3560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3780 225 (by decide +kernel)) (Block.ok.part holds20_1 0 3560 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3780)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3780 (by decide +kernel))

theorem holds18_71 : Block.ok 16 data18_71 :=
  Block.pass (b := (Block.add (Block.part data19_82 3291 701) data19_83)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_82 3291 701 (by decide +kernel)) holds19_83)

theorem holds18_70 : Block.ok 16 data18_70 :=
  Block.pass (b := (Block.add (Block.part data19_81 2525 1467) (Block.part data19_82 0 3291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_81 2525 1467 (by decide +kernel)) (Block.ok.part holds19_82 0 3291 (by decide +kernel)))

theorem holds18_69 : Block.ok 16 data18_69 :=
  Block.pass (b := (Block.add (Block.part data19_80 1843 2149) (Block.part data19_81 0 2525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_80 1843 2149 (by decide +kernel)) (Block.ok.part holds19_81 0 2525 (by decide +kernel)))

theorem holds18_68 : Block.ok 16 data18_68 :=
  Block.pass (b := (Block.add (Block.part data19_79 1084 2907) (Block.part data19_80 0 1843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_79 1084 2907 (by decide +kernel)) (Block.ok.part holds19_80 0 1843 (by decide +kernel)))

theorem holds18_67 : Block.ok 16 data18_67 :=
  Block.pass (b := (Block.add (Block.part data19_78 469 3523) (Block.part data19_79 0 1084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_78 469 3523 (by decide +kernel)) (Block.ok.part holds19_79 0 1084 (by decide +kernel)))

theorem holds18_66 : Block.ok 16 data18_66 :=
  Block.pass (b := (Block.add (Block.part data19_76 3888 104) (Block.add data19_77 (Block.part data19_78 0 469)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_76 3888 104 (by decide +kernel)) (Block.ok.add holds19_77 (Block.ok.part holds19_78 0 469 (by decide +kernel))))
