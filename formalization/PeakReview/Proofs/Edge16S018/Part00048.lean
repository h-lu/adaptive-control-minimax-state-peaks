module

public import PeakReview.Proofs.Edge16S018.Part00041

/-! Terminal root 16. The kernel checks every transition on 168,516 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S018
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_37 857 3113) (Block.part data21_38 0 412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 857 3113 (by decide +kernel)) (Block.ok.part holds21_38 0 412 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_36 1237 2733) (Block.part data21_37 0 857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 1237 2733 (by decide +kernel)) (Block.ok.part holds21_37 0 857 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_35 1586 2384) (Block.part data21_36 0 1237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 1586 2384 (by decide +kernel)) (Block.ok.part holds21_36 0 1237 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_34 1839 2131) (Block.part data21_35 0 1586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 1839 2131 (by decide +kernel)) (Block.ok.part holds21_35 0 1586 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_33 2109 1862) (Block.part data21_34 0 1839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 2109 1862 (by decide +kernel)) (Block.ok.part holds21_34 0 1839 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_32 2409 1561) (Block.part data21_33 0 2109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 2409 1561 (by decide +kernel)) (Block.ok.part holds21_33 0 2109 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_31 2805 1165) (Block.part data21_32 0 2409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 2805 1165 (by decide +kernel)) (Block.ok.part holds21_32 0 2409 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_30 3120 850) (Block.part data21_31 0 2805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 3120 850 (by decide +kernel)) (Block.ok.part holds21_31 0 2805 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_29 3322 648) (Block.part data21_30 0 3120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 3322 648 (by decide +kernel)) (Block.ok.part holds21_30 0 3120 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_28 3405 565) (Block.part data21_29 0 3322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 3405 565 (by decide +kernel)) (Block.ok.part holds21_29 0 3322 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_27 3456 514) (Block.part data21_28 0 3405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 3456 514 (by decide +kernel)) (Block.ok.part holds21_28 0 3405 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_26 3601 370) (Block.part data21_27 0 3456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 3601 370 (by decide +kernel)) (Block.ok.part holds21_27 0 3456 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_25 3689 281) (Block.part data21_26 0 3601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 3689 281 (by decide +kernel)) (Block.ok.part holds21_26 0 3601 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_24 3811 159) (Block.part data21_25 0 3689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 3811 159 (by decide +kernel)) (Block.ok.part holds21_25 0 3689 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_23 3905 65) (Block.part data21_24 0 3811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 3905 65 (by decide +kernel)) (Block.ok.part holds21_24 0 3811 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_22 3841 129) (Block.part data21_23 0 3905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 3841 129 (by decide +kernel)) (Block.ok.part holds21_23 0 3905 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_21 3803 167) (Block.part data21_22 0 3841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 3803 167 (by decide +kernel)) (Block.ok.part holds21_22 0 3841 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_20 3745 226) (Block.part data21_21 0 3803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 3745 226 (by decide +kernel)) (Block.ok.part holds21_21 0 3803 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_19 3586 384) (Block.part data21_20 0 3745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 3586 384 (by decide +kernel)) (Block.ok.part holds21_20 0 3745 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_18 3492 478) (Block.part data21_19 0 3586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 3492 478 (by decide +kernel)) (Block.ok.part holds21_19 0 3586 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_17 3416 554) (Block.part data21_18 0 3492))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 3416 554 (by decide +kernel)) (Block.ok.part holds21_18 0 3492 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_16 3255 715) (Block.part data21_17 0 3416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 3255 715 (by decide +kernel)) (Block.ok.part holds21_17 0 3416 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_15 3223 747) (Block.part data21_16 0 3255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 3223 747 (by decide +kernel)) (Block.ok.part holds21_16 0 3255 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_14 3250 720) (Block.part data21_15 0 3223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 3250 720 (by decide +kernel)) (Block.ok.part holds21_15 0 3223 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_13 3350 621) (Block.part data21_14 0 3250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 3350 621 (by decide +kernel)) (Block.ok.part holds21_14 0 3250 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_12 3181 789) (Block.part data21_13 0 3350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3181 789 (by decide +kernel)) (Block.ok.part holds21_13 0 3350 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_11 2908 1062) (Block.part data21_12 0 3181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2908 1062 (by decide +kernel)) (Block.ok.part holds21_12 0 3181 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_10 2752 1218) (Block.part data21_11 0 2908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2752 1218 (by decide +kernel)) (Block.ok.part holds21_11 0 2908 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_9 2376 1594) (Block.part data21_10 0 2752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2376 1594 (by decide +kernel)) (Block.ok.part holds21_10 0 2752 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_8 1923 2047) (Block.part data21_9 0 2376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1923 2047 (by decide +kernel)) (Block.ok.part holds21_9 0 2376 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_7 1648 2322) (Block.part data21_8 0 1923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1648 2322 (by decide +kernel)) (Block.ok.part holds21_8 0 1923 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_6 1501 2470) (Block.part data21_7 0 1648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1501 2470 (by decide +kernel)) (Block.ok.part holds21_7 0 1648 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_5 1321 2649) (Block.part data21_6 0 1501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 1321 2649 (by decide +kernel)) (Block.ok.part holds21_6 0 1501 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_4 1075 2895) (Block.part data21_5 0 1321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1075 2895 (by decide +kernel)) (Block.ok.part holds21_5 0 1321 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_3 824 3146) (Block.part data21_4 0 1075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 824 3146 (by decide +kernel)) (Block.ok.part holds21_4 0 1075 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_2 589 3381) (Block.part data21_3 0 824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 589 3381 (by decide +kernel)) (Block.ok.part holds21_3 0 824 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 326 3644) (Block.part data21_2 0 589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 326 3644 (by decide +kernel)) (Block.ok.part holds21_2 0 589 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 326 (by decide +kernel)))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.part data20_55 389 3628)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_55 389 3628 (by decide +kernel))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_54 652 3364) (Block.part data20_55 0 389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_54 652 3364 (by decide +kernel)) (Block.ok.part holds20_55 0 389 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part data20_53 841 3175) (Block.part data20_54 0 652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 841 3175 (by decide +kernel)) (Block.ok.part holds20_54 0 652 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_52 874 3142) (Block.part data20_53 0 841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 874 3142 (by decide +kernel)) (Block.ok.part holds20_53 0 841 (by decide +kernel)))
