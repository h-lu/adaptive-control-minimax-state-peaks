module

public import PeakReview.Proofs.Edge16S098.Part00027

/-! Terminal root 16. The kernel checks every transition on 166,089 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S098
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part data23_33 2986 966) (Block.part data23_34 0 3281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_33 2986 966 (by decide +kernel)) (Block.ok.part holds23_34 0 3281 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part data23_32 2912 1039) (Block.part data23_33 0 2986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_32 2912 1039 (by decide +kernel)) (Block.ok.part holds23_33 0 2986 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part data23_31 2846 1106) (Block.part data23_32 0 2912))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 2846 1106 (by decide +kernel)) (Block.ok.part holds23_32 0 2912 (by decide +kernel)))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_30 2843 1109) (Block.part data23_31 0 2846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 2843 1109 (by decide +kernel)) (Block.ok.part holds23_31 0 2846 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part data23_29 2842 1110) (Block.part data23_30 0 2843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 2842 1110 (by decide +kernel)) (Block.ok.part holds23_30 0 2843 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_28 2669 1283) (Block.part data23_29 0 2842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_28 2669 1283 (by decide +kernel)) (Block.ok.part holds23_29 0 2842 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_27 2579 1372) (Block.part data23_28 0 2669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 2579 1372 (by decide +kernel)) (Block.ok.part holds23_28 0 2669 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_26 2510 1442) (Block.part data23_27 0 2579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 2510 1442 (by decide +kernel)) (Block.ok.part holds23_27 0 2579 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_25 2397 1555) (Block.part data23_26 0 2510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 2397 1555 (by decide +kernel)) (Block.ok.part holds23_26 0 2510 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_24 2414 1538) (Block.part data23_25 0 2397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 2414 1538 (by decide +kernel)) (Block.ok.part holds23_25 0 2397 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_23 2396 1555) (Block.part data23_24 0 2414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 2396 1555 (by decide +kernel)) (Block.ok.part holds23_24 0 2414 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_22 2515 1437) (Block.part data23_23 0 2396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 2515 1437 (by decide +kernel)) (Block.ok.part holds23_23 0 2396 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_21 2699 1253) (Block.part data23_22 0 2515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 2699 1253 (by decide +kernel)) (Block.ok.part holds23_22 0 2515 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_20 2756 1196) (Block.part data23_21 0 2699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 2756 1196 (by decide +kernel)) (Block.ok.part holds23_21 0 2699 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_19 2834 1118) (Block.part data23_20 0 2756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 2834 1118 (by decide +kernel)) (Block.ok.part holds23_20 0 2756 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_18 3006 945) (Block.part data23_19 0 2834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 3006 945 (by decide +kernel)) (Block.ok.part holds23_19 0 2834 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_17 3342 610) (Block.part data23_18 0 3006))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 3342 610 (by decide +kernel)) (Block.ok.part holds23_18 0 3006 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_16 3727 225) (Block.part data23_17 0 3342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 3727 225 (by decide +kernel)) (Block.ok.part holds23_17 0 3342 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.part data23_16 320 3407)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_16 320 3407 (by decide +kernel))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_15 676 3276) (Block.part data23_16 0 320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 676 3276 (by decide +kernel)) (Block.ok.part holds23_16 0 320 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_14 1109 2843) (Block.part data23_15 0 676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 1109 2843 (by decide +kernel)) (Block.ok.part holds23_15 0 676 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_13 1359 2592) (Block.part data23_14 0 1109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 1359 2592 (by decide +kernel)) (Block.ok.part holds23_14 0 1109 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_12 1635 2317) (Block.part data23_13 0 1359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 1635 2317 (by decide +kernel)) (Block.ok.part holds23_13 0 1359 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_11 1989 1963) (Block.part data23_12 0 1635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 1989 1963 (by decide +kernel)) (Block.ok.part holds23_12 0 1635 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_10 2707 1245) (Block.part data23_11 0 1989))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 2707 1245 (by decide +kernel)) (Block.ok.part holds23_11 0 1989 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_9 3537 414) (Block.part data23_10 0 2707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 3537 414 (by decide +kernel)) (Block.ok.part holds23_10 0 2707 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.part data23_9 286 3251)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_9 286 3251 (by decide +kernel))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_8 762 3190) (Block.part data23_9 0 286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 762 3190 (by decide +kernel)) (Block.ok.part holds23_9 0 286 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_7 1202 2750) (Block.part data23_8 0 762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 1202 2750 (by decide +kernel)) (Block.ok.part holds23_8 0 762 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_6 1897 2055) (Block.part data23_7 0 1202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 1897 2055 (by decide +kernel)) (Block.ok.part holds23_7 0 1202 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_5 2723 1229) (Block.part data23_6 0 1897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2723 1229 (by decide +kernel)) (Block.ok.part holds23_6 0 1897 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_4 3398 553) (Block.part data23_5 0 2723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3398 553 (by decide +kernel)) (Block.ok.part holds23_5 0 2723 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 3726 226) (Block.part data23_4 0 3398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 3726 226 (by decide +kernel)) (Block.ok.part holds23_4 0 3398 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.part data23_3 362 3364)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_3 362 3364 (by decide +kernel))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 1164 2788) (Block.part data23_3 0 362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 1164 2788 (by decide +kernel)) (Block.ok.part holds23_3 0 362 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 1906 2046) (Block.part data23_2 0 1164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1906 2046 (by decide +kernel)) (Block.ok.part holds23_2 0 1164 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2616 1335) (Block.part data23_1 0 1906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2616 1335 (by decide +kernel)) (Block.ok.part holds23_1 0 1906 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2616)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2616 (by decide +kernel))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.part data22_39 146 3804)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_39 146 3804 (by decide +kernel))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_38 291 3659) (Block.part data22_39 0 146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 291 3659 (by decide +kernel)) (Block.ok.part holds22_39 0 146 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_37 225 3724) (Block.part data22_38 0 291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 225 3724 (by decide +kernel)) (Block.ok.part holds22_38 0 291 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_35 3894 55) (Block.add data22_36 (Block.part data22_37 0 225)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 3894 55 (by decide +kernel)) (Block.ok.add holds22_36 (Block.ok.part holds22_37 0 225 (by decide +kernel))))
