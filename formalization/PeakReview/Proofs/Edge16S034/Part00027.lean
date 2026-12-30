module

public import PeakReview.Proofs.Edge16S034.Part00020

/-! Terminal root 16. The kernel checks every transition on 166,957 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S034
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_20 1036 2916) (Block.part data25_21 0 1506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_20 1036 2916 (by decide +kernel)) (Block.ok.part holds25_21 0 1506 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_19 517 3434) (Block.part data25_20 0 1036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 517 3434 (by decide +kernel)) (Block.ok.part holds25_20 0 1036 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_18 97 3854) (Block.part data25_19 0 517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_18 97 3854 (by decide +kernel)) (Block.ok.part holds25_19 0 517 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part data25_16 3801 151) (Block.add data25_17 (Block.part data25_18 0 97)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 3801 151 (by decide +kernel)) (Block.ok.add holds25_17 (Block.ok.part holds25_18 0 97 (by decide +kernel))))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_15 3363 588) (Block.part data25_16 0 3801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 3363 588 (by decide +kernel)) (Block.ok.part holds25_16 0 3801 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_14 3037 914) (Block.part data25_15 0 3363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 3037 914 (by decide +kernel)) (Block.ok.part holds25_15 0 3363 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_13 2975 976) (Block.part data25_14 0 3037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 2975 976 (by decide +kernel)) (Block.ok.part holds25_14 0 3037 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_12 2967 985) (Block.part data25_13 0 2975))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 2967 985 (by decide +kernel)) (Block.ok.part holds25_13 0 2975 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_11 2862 1089) (Block.part data25_12 0 2967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 2862 1089 (by decide +kernel)) (Block.ok.part holds25_12 0 2967 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_10 2858 1093) (Block.part data25_11 0 2862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 2858 1093 (by decide +kernel)) (Block.ok.part holds25_11 0 2862 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_9 2852 1099) (Block.part data25_10 0 2858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 2852 1099 (by decide +kernel)) (Block.ok.part holds25_10 0 2858 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_8 2803 1149) (Block.part data25_9 0 2852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 2803 1149 (by decide +kernel)) (Block.ok.part holds25_9 0 2852 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_7 2787 1164) (Block.part data25_8 0 2803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 2787 1164 (by decide +kernel)) (Block.ok.part holds25_8 0 2803 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_6 2745 1206) (Block.part data25_7 0 2787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 2745 1206 (by decide +kernel)) (Block.ok.part holds25_7 0 2787 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_5 3028 923) (Block.part data25_6 0 2745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 3028 923 (by decide +kernel)) (Block.ok.part holds25_6 0 2745 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_4 3380 572) (Block.part data25_5 0 3028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 3380 572 (by decide +kernel)) (Block.ok.part holds25_5 0 3028 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_3 3659 292) (Block.part data25_4 0 3380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 3659 292 (by decide +kernel)) (Block.ok.part holds25_4 0 3380 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.part data25_3 189 3470)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_3 189 3470 (by decide +kernel))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 613 3338) (Block.part data25_3 0 189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 613 3338 (by decide +kernel)) (Block.ok.part holds25_3 0 189 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 1325 2626) (Block.part data25_2 0 613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 1325 2626 (by decide +kernel)) (Block.ok.part holds25_2 0 613 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 2551 1400) (Block.part data25_1 0 1325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2551 1400 (by decide +kernel)) (Block.ok.part holds25_1 0 1325 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 2551)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 2551 (by decide +kernel))

theorem holds23_38 : Block.ok 16 data23_38 :=
  Block.pass (b := (Block.part data24_39 376 3642)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_39 376 3642 (by decide +kernel))

theorem holds23_37 : Block.ok 16 data23_37 :=
  Block.pass (b := (Block.add (Block.part data24_38 838 3179) (Block.part data24_39 0 376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_38 838 3179 (by decide +kernel)) (Block.ok.part holds24_39 0 376 (by decide +kernel)))

theorem holds23_36 : Block.ok 16 data23_36 :=
  Block.pass (b := (Block.add (Block.part data24_37 1259 2758) (Block.part data24_38 0 838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_37 1259 2758 (by decide +kernel)) (Block.ok.part holds24_38 0 838 (by decide +kernel)))

theorem holds23_35 : Block.ok 16 data23_35 :=
  Block.pass (b := (Block.add (Block.part data24_36 1926 2091) (Block.part data24_37 0 1259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_36 1926 2091 (by decide +kernel)) (Block.ok.part holds24_37 0 1259 (by decide +kernel)))

theorem holds23_34 : Block.ok 16 data23_34 :=
  Block.pass (b := (Block.add (Block.part data24_35 2484 1533) (Block.part data24_36 0 1926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_35 2484 1533 (by decide +kernel)) (Block.ok.part holds24_36 0 1926 (by decide +kernel)))

theorem holds23_33 : Block.ok 16 data23_33 :=
  Block.pass (b := (Block.add (Block.part data24_34 2874 1143) (Block.part data24_35 0 2484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_34 2874 1143 (by decide +kernel)) (Block.ok.part holds24_35 0 2484 (by decide +kernel)))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.add (Block.part data24_33 3119 899) (Block.part data24_34 0 2874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_33 3119 899 (by decide +kernel)) (Block.ok.part holds24_34 0 2874 (by decide +kernel)))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part data24_32 3442 575) (Block.part data24_33 0 3119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_32 3442 575 (by decide +kernel)) (Block.ok.part holds24_33 0 3119 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part data24_31 3389 628) (Block.part data24_32 0 3442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_31 3389 628 (by decide +kernel)) (Block.ok.part holds24_32 0 3442 (by decide +kernel)))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part data24_30 3315 702) (Block.part data24_31 0 3389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_30 3315 702 (by decide +kernel)) (Block.ok.part holds24_31 0 3389 (by decide +kernel)))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part data24_29 3369 648) (Block.part data24_30 0 3315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_29 3369 648 (by decide +kernel)) (Block.ok.part holds24_30 0 3315 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_28 3372 645) (Block.part data24_29 0 3369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_28 3372 645 (by decide +kernel)) (Block.ok.part holds24_29 0 3369 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part data24_27 3218 799) (Block.part data24_28 0 3372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_27 3218 799 (by decide +kernel)) (Block.ok.part holds24_28 0 3372 (by decide +kernel)))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_26 2972 1046) (Block.part data24_27 0 3218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_26 2972 1046 (by decide +kernel)) (Block.ok.part holds24_27 0 3218 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_25 2566 1451) (Block.part data24_26 0 2972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 2566 1451 (by decide +kernel)) (Block.ok.part holds24_26 0 2972 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_24 2333 1684) (Block.part data24_25 0 2566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 2333 1684 (by decide +kernel)) (Block.ok.part holds24_25 0 2566 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_23 1967 2050) (Block.part data24_24 0 2333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 1967 2050 (by decide +kernel)) (Block.ok.part holds24_24 0 2333 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_22 1565 2452) (Block.part data24_23 0 1967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 1565 2452 (by decide +kernel)) (Block.ok.part holds24_23 0 1967 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_21 1346 2671) (Block.part data24_22 0 1565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 1346 2671 (by decide +kernel)) (Block.ok.part holds24_22 0 1565 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_20 1152 2865) (Block.part data24_21 0 1346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 1152 2865 (by decide +kernel)) (Block.ok.part holds24_21 0 1346 (by decide +kernel)))
