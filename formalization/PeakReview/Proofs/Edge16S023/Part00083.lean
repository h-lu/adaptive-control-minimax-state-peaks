module

public import PeakReview.Proofs.Edge16S023.Part00076

/-! Terminal root 16. The kernel checks every transition on 165,852 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_36 449 3515) (Block.part data17_37 0 1927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 449 3515 (by decide +kernel)) (Block.ok.part holds17_37 0 1927 (by decide +kernel)))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_34 2851 1113) (Block.add data17_35 (Block.part data17_36 0 449)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 2851 1113 (by decide +kernel)) (Block.ok.add holds17_35 (Block.ok.part holds17_36 0 449 (by decide +kernel))))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_33 1277 2687) (Block.part data17_34 0 2851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 1277 2687 (by decide +kernel)) (Block.ok.part holds17_34 0 2851 (by decide +kernel)))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_31 3712 252) (Block.add data17_32 (Block.part data17_33 0 1277)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 3712 252 (by decide +kernel)) (Block.ok.add holds17_32 (Block.ok.part holds17_33 0 1277 (by decide +kernel))))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_30 2196 1768) (Block.part data17_31 0 3712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 2196 1768 (by decide +kernel)) (Block.ok.part holds17_31 0 3712 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_29 798 3166) (Block.part data17_30 0 2196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 798 3166 (by decide +kernel)) (Block.ok.part holds17_30 0 2196 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_27 3265 699) (Block.add data17_28 (Block.part data17_29 0 798)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 3265 699 (by decide +kernel)) (Block.ok.add holds17_28 (Block.ok.part holds17_29 0 798 (by decide +kernel))))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_26 1775 2190) (Block.part data17_27 0 3265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 1775 2190 (by decide +kernel)) (Block.ok.part holds17_27 0 3265 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_25 351 3613) (Block.part data17_26 0 1775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 351 3613 (by decide +kernel)) (Block.ok.part holds17_26 0 1775 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_23 3015 949) (Block.add data17_24 (Block.part data17_25 0 351)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 3015 949 (by decide +kernel)) (Block.ok.add holds17_24 (Block.ok.part holds17_25 0 351 (by decide +kernel))))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_22 1660 2304) (Block.part data17_23 0 3015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 1660 2304 (by decide +kernel)) (Block.ok.part holds17_23 0 3015 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_21 408 3557) (Block.part data17_22 0 1660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 408 3557 (by decide +kernel)) (Block.ok.part holds17_22 0 1660 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 3127 837) (Block.add data17_20 (Block.part data17_21 0 408)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 3127 837 (by decide +kernel)) (Block.ok.add holds17_20 (Block.ok.part holds17_21 0 408 (by decide +kernel))))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_18 1919 2045) (Block.part data17_19 0 3127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 1919 2045 (by decide +kernel)) (Block.ok.part holds17_19 0 3127 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_17 587 3377) (Block.part data17_18 0 1919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 587 3377 (by decide +kernel)) (Block.ok.part holds17_18 0 1919 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 3385 579) (Block.add data17_16 (Block.part data17_17 0 587)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 3385 579 (by decide +kernel)) (Block.ok.add holds17_16 (Block.ok.part holds17_17 0 587 (by decide +kernel))))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 2054 1910) (Block.part data17_15 0 3385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 2054 1910 (by decide +kernel)) (Block.ok.part holds17_15 0 3385 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_13 687 3277) (Block.part data17_14 0 2054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 687 3277 (by decide +kernel)) (Block.ok.part holds17_14 0 2054 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 3457 507) (Block.add data17_12 (Block.part data17_13 0 687)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 3457 507 (by decide +kernel)) (Block.ok.add holds17_12 (Block.ok.part holds17_13 0 687 (by decide +kernel))))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 2171 1794) (Block.part data17_11 0 3457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 2171 1794 (by decide +kernel)) (Block.ok.part holds17_11 0 3457 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_9 880 3084) (Block.part data17_10 0 2171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 880 3084 (by decide +kernel)) (Block.ok.part holds17_10 0 2171 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 3543 421) (Block.add data17_8 (Block.part data17_9 0 880)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3543 421 (by decide +kernel)) (Block.ok.add holds17_8 (Block.ok.part holds17_9 0 880 (by decide +kernel))))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 2341 1623) (Block.part data17_7 0 3543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2341 1623 (by decide +kernel)) (Block.ok.part holds17_7 0 3543 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 1142 2823) (Block.part data17_6 0 2341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 1142 2823 (by decide +kernel)) (Block.ok.part holds17_6 0 2341 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3944 20) (Block.add data17_4 (Block.part data17_5 0 1142)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3944 20 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 1142 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2771 1193) (Block.part data17_3 0 3944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2771 1193 (by decide +kernel)) (Block.ok.part holds17_3 0 3944 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1468 2496) (Block.part data17_2 0 2771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1468 2496 (by decide +kernel)) (Block.ok.part holds17_2 0 2771 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1468 (by decide +kernel)))

theorem holds15_21 : Block.ok 16 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_30 1944 1978) data16_31)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_30 1944 1978 (by decide +kernel)) holds16_31)

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_29 63 3859) (Block.part data16_30 0 1944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 63 3859 (by decide +kernel)) (Block.ok.part holds16_30 0 1944 (by decide +kernel)))

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_27 2054 1868) (Block.add data16_28 (Block.part data16_29 0 63)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 2054 1868 (by decide +kernel)) (Block.ok.add holds16_28 (Block.ok.part holds16_29 0 63 (by decide +kernel))))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_26 213 3709) (Block.part data16_27 0 2054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 213 3709 (by decide +kernel)) (Block.ok.part holds16_27 0 2054 (by decide +kernel)))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_24 2116 1806) (Block.add data16_25 (Block.part data16_26 0 213)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 2116 1806 (by decide +kernel)) (Block.ok.add holds16_25 (Block.ok.part holds16_26 0 213 (by decide +kernel))))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_23 216 3706) (Block.part data16_24 0 2116))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 216 3706 (by decide +kernel)) (Block.ok.part holds16_24 0 2116 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_21 2366 1556) (Block.add data16_22 (Block.part data16_23 0 216)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 2366 1556 (by decide +kernel)) (Block.ok.add holds16_22 (Block.ok.part holds16_23 0 216 (by decide +kernel))))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_20 451 3471) (Block.part data16_21 0 2366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 451 3471 (by decide +kernel)) (Block.ok.part holds16_21 0 2366 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_18 2590 1332) (Block.add data16_19 (Block.part data16_20 0 451)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2590 1332 (by decide +kernel)) (Block.ok.add holds16_19 (Block.ok.part holds16_20 0 451 (by decide +kernel))))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_17 809 3113) (Block.part data16_18 0 2590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 809 3113 (by decide +kernel)) (Block.ok.part holds16_18 0 2590 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_15 3239 683) (Block.add data16_16 (Block.part data16_17 0 809)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3239 683 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 809 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_14 1540 2382) (Block.part data16_15 0 3239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 1540 2382 (by decide +kernel)) (Block.ok.part holds16_15 0 3239 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 3803 119) (Block.add data16_13 (Block.part data16_14 0 1540)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 3803 119 (by decide +kernel)) (Block.ok.add holds16_13 (Block.ok.part holds16_14 0 1540 (by decide +kernel))))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 2230 1692) (Block.part data16_12 0 3803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 2230 1692 (by decide +kernel)) (Block.ok.part holds16_12 0 3803 (by decide +kernel)))
