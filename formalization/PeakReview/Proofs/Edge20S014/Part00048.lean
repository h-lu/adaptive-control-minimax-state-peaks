module

public import PeakReview.Proofs.Edge20S014.Part00041

/-! Terminal root 20. The kernel checks every transition on 168,056 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_43 : Block.ok 20 data15_43 :=
  Block.pass (b := (Block.add (Block.part data16_50 2773 1231) (Block.part data16_51 0 3647))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_50 2773 1231 (by decide +kernel)) (Block.ok.part holds16_51 0 3647 (by decide +kernel)))

theorem holds15_42 : Block.ok 20 data15_42 :=
  Block.pass (b := (Block.add (Block.part data16_49 1749 2255) (Block.part data16_50 0 2773))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_49 1749 2255 (by decide +kernel)) (Block.ok.part holds16_50 0 2773 (by decide +kernel)))

theorem holds15_41 : Block.ok 20 data15_41 :=
  Block.pass (b := (Block.add (Block.part data16_48 906 3097) (Block.part data16_49 0 1749))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_48 906 3097 (by decide +kernel)) (Block.ok.part holds16_49 0 1749 (by decide +kernel)))

theorem holds15_40 : Block.ok 20 data15_40 :=
  Block.pass (b := (Block.add (Block.part data16_47 94 3910) (Block.part data16_48 0 906))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_47 94 3910 (by decide +kernel)) (Block.ok.part holds16_48 0 906 (by decide +kernel)))

theorem holds15_39 : Block.ok 20 data15_39 :=
  Block.pass (b := (Block.add (Block.part data16_45 3224 780) (Block.add data16_46 (Block.part data16_47 0 94)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_45 3224 780 (by decide +kernel)) (Block.ok.add holds16_46 (Block.ok.part holds16_47 0 94 (by decide +kernel))))

theorem holds15_38 : Block.ok 20 data15_38 :=
  Block.pass (b := (Block.add (Block.part data16_44 2338 1666) (Block.part data16_45 0 3224))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_44 2338 1666 (by decide +kernel)) (Block.ok.part holds16_45 0 3224 (by decide +kernel)))

theorem holds15_37 : Block.ok 20 data15_37 :=
  Block.pass (b := (Block.add (Block.part data16_43 1476 2528) (Block.part data16_44 0 2338))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_43 1476 2528 (by decide +kernel)) (Block.ok.part holds16_44 0 2338 (by decide +kernel)))

theorem holds15_36 : Block.ok 20 data15_36 :=
  Block.pass (b := (Block.add (Block.part data16_42 649 3355) (Block.part data16_43 0 1476))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_42 649 3355 (by decide +kernel)) (Block.ok.part holds16_43 0 1476 (by decide +kernel)))

theorem holds15_35 : Block.ok 20 data15_35 :=
  Block.pass (b := (Block.add (Block.part data16_40 3801 202) (Block.add data16_41 (Block.part data16_42 0 649)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_40 3801 202 (by decide +kernel)) (Block.ok.add holds16_41 (Block.ok.part holds16_42 0 649 (by decide +kernel))))

theorem holds15_34 : Block.ok 20 data15_34 :=
  Block.pass (b := (Block.add (Block.part data16_39 2988 1016) (Block.part data16_40 0 3801))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_39 2988 1016 (by decide +kernel)) (Block.ok.part holds16_40 0 3801 (by decide +kernel)))

theorem holds15_33 : Block.ok 20 data15_33 :=
  Block.pass (b := (Block.add (Block.part data16_38 2245 1759) (Block.part data16_39 0 2988))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_38 2245 1759 (by decide +kernel)) (Block.ok.part holds16_39 0 2988 (by decide +kernel)))

theorem holds15_32 : Block.ok 20 data15_32 :=
  Block.pass (b := (Block.add (Block.part data16_37 1586 2418) (Block.part data16_38 0 2245))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_37 1586 2418 (by decide +kernel)) (Block.ok.part holds16_38 0 2245 (by decide +kernel)))

theorem holds15_31 : Block.ok 20 data15_31 :=
  Block.pass (b := (Block.add (Block.part data16_36 758 3246) (Block.part data16_37 0 1586))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_36 758 3246 (by decide +kernel)) (Block.ok.part holds16_37 0 1586 (by decide +kernel)))

theorem holds15_30 : Block.ok 20 data15_30 :=
  Block.pass (b := (Block.add (Block.part data16_34 3971 33) (Block.add data16_35 (Block.part data16_36 0 758)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_34 3971 33 (by decide +kernel)) (Block.ok.add holds16_35 (Block.ok.part holds16_36 0 758 (by decide +kernel))))

theorem holds15_29 : Block.ok 20 data15_29 :=
  Block.pass (b := (Block.add (Block.part data16_33 3297 707) (Block.part data16_34 0 3971))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_33 3297 707 (by decide +kernel)) (Block.ok.part holds16_34 0 3971 (by decide +kernel)))

theorem holds15_28 : Block.ok 20 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_32 2555 1448) (Block.part data16_33 0 3297))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_32 2555 1448 (by decide +kernel)) (Block.ok.part holds16_33 0 3297 (by decide +kernel)))

theorem holds15_27 : Block.ok 20 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_31 1892 2112) (Block.part data16_32 0 2555))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_31 1892 2112 (by decide +kernel)) (Block.ok.part holds16_32 0 2555 (by decide +kernel)))

theorem holds15_26 : Block.ok 20 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_30 1188 2816) (Block.part data16_31 0 1892))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_30 1188 2816 (by decide +kernel)) (Block.ok.part holds16_31 0 1892 (by decide +kernel)))

theorem holds15_25 : Block.ok 20 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_29 579 3425) (Block.part data16_30 0 1188))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 579 3425 (by decide +kernel)) (Block.ok.part holds16_30 0 1188 (by decide +kernel)))

theorem holds15_24 : Block.ok 20 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_27 3986 18) (Block.add data16_28 (Block.part data16_29 0 579)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 3986 18 (by decide +kernel)) (Block.ok.add holds16_28 (Block.ok.part holds16_29 0 579 (by decide +kernel))))

theorem holds15_23 : Block.ok 20 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_26 3314 690) (Block.part data16_27 0 3986))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 3314 690 (by decide +kernel)) (Block.ok.part holds16_27 0 3986 (by decide +kernel)))

theorem holds15_22 : Block.ok 20 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_25 2758 1246) (Block.part data16_26 0 3314))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 2758 1246 (by decide +kernel)) (Block.ok.part holds16_26 0 3314 (by decide +kernel)))

theorem holds15_21 : Block.ok 20 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_24 2351 1652) (Block.part data16_25 0 2758))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 2351 1652 (by decide +kernel)) (Block.ok.part holds16_25 0 2758 (by decide +kernel)))

theorem holds15_20 : Block.ok 20 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_23 1774 2230) (Block.part data16_24 0 2351))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 1774 2230 (by decide +kernel)) (Block.ok.part holds16_24 0 2351 (by decide +kernel)))

theorem holds15_19 : Block.ok 20 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_22 1149 2855) (Block.part data16_23 0 1774))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 1149 2855 (by decide +kernel)) (Block.ok.part holds16_23 0 1774 (by decide +kernel)))

theorem holds15_18 : Block.ok 20 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_21 364 3640) (Block.part data16_22 0 1149))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 364 3640 (by decide +kernel)) (Block.ok.part holds16_22 0 1149 (by decide +kernel)))

theorem holds15_17 : Block.ok 20 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_19 3679 325) (Block.add data16_20 (Block.part data16_21 0 364)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 3679 325 (by decide +kernel)) (Block.ok.add holds16_20 (Block.ok.part holds16_21 0 364 (by decide +kernel))))

theorem holds15_16 : Block.ok 20 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_18 2903 1101) (Block.part data16_19 0 3679))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2903 1101 (by decide +kernel)) (Block.ok.part holds16_19 0 3679 (by decide +kernel)))

theorem holds15_15 : Block.ok 20 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_17 2138 1866) (Block.part data16_18 0 2903))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 2138 1866 (by decide +kernel)) (Block.ok.part holds16_18 0 2903 (by decide +kernel)))

theorem holds15_14 : Block.ok 20 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_16 1318 2685) (Block.part data16_17 0 2138))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 1318 2685 (by decide +kernel)) (Block.ok.part holds16_17 0 2138 (by decide +kernel)))

theorem holds15_13 : Block.ok 20 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_15 432 3572) (Block.part data16_16 0 1318))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 432 3572 (by decide +kernel)) (Block.ok.part holds16_16 0 1318 (by decide +kernel)))

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_13 3613 391) (Block.add data16_14 (Block.part data16_15 0 432)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 3613 391 (by decide +kernel)) (Block.ok.add holds16_14 (Block.ok.part holds16_15 0 432 (by decide +kernel))))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_12 2658 1346) (Block.part data16_13 0 3613))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 2658 1346 (by decide +kernel)) (Block.ok.part holds16_13 0 3613 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_11 1780 2224) (Block.part data16_12 0 2658))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1780 2224 (by decide +kernel)) (Block.ok.part holds16_12 0 2658 (by decide +kernel)))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_10 1010 2994) (Block.part data16_11 0 1780))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 1010 2994 (by decide +kernel)) (Block.ok.part holds16_11 0 1780 (by decide +kernel)))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_9 324 3680) (Block.part data16_10 0 1010))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 324 3680 (by decide +kernel)) (Block.ok.part holds16_10 0 1010 (by decide +kernel)))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_7 3677 327) (Block.add data16_8 (Block.part data16_9 0 324)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 3677 327 (by decide +kernel)) (Block.ok.add holds16_8 (Block.ok.part holds16_9 0 324 (by decide +kernel))))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_6 3078 926) (Block.part data16_7 0 3677))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 3078 926 (by decide +kernel)) (Block.ok.part holds16_7 0 3677 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 2424 1580) (Block.part data16_6 0 3078))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 2424 1580 (by decide +kernel)) (Block.ok.part holds16_6 0 3078 (by decide +kernel)))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 1808 2196) (Block.part data16_5 0 2424))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1808 2196 (by decide +kernel)) (Block.ok.part holds16_5 0 2424 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 1397 2607) (Block.part data16_4 0 1808))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 1397 2607 (by decide +kernel)) (Block.ok.part holds16_4 0 1808 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 1026 2978) (Block.part data16_3 0 1397))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 1026 2978 (by decide +kernel)) (Block.ok.part holds16_3 0 1397 (by decide +kernel)))
