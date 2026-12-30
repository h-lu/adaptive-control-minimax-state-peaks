module

public import PeakReview.Proofs.Edge16S090.Part00041

/-! Terminal root 16. The kernel checks every transition on 166,811 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part data22_43 1508 2481) (Block.part data22_44 0 1100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_43 1508 2481 (by decide +kernel)) (Block.ok.part holds22_44 0 1100 (by decide +kernel)))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part data22_42 1796 2192) (Block.part data22_43 0 1508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_42 1796 2192 (by decide +kernel)) (Block.ok.part holds22_43 0 1508 (by decide +kernel)))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_41 2039 1949) (Block.part data22_42 0 1796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_41 2039 1949 (by decide +kernel)) (Block.ok.part holds22_42 0 1796 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_40 2217 1772) (Block.part data22_41 0 2039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_40 2217 1772 (by decide +kernel)) (Block.ok.part holds22_41 0 2039 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_39 2352 1636) (Block.part data22_40 0 2217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_39 2352 1636 (by decide +kernel)) (Block.ok.part holds22_40 0 2217 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_38 2500 1488) (Block.part data22_39 0 2352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 2500 1488 (by decide +kernel)) (Block.ok.part holds22_39 0 2352 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_37 2646 1343) (Block.part data22_38 0 2500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 2646 1343 (by decide +kernel)) (Block.ok.part holds22_38 0 2500 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_36 2909 1079) (Block.part data22_37 0 2646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 2909 1079 (by decide +kernel)) (Block.ok.part holds22_37 0 2646 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_35 3033 955) (Block.part data22_36 0 2909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 3033 955 (by decide +kernel)) (Block.ok.part holds22_36 0 2909 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_34 3133 856) (Block.part data22_35 0 3033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 3133 856 (by decide +kernel)) (Block.ok.part holds22_35 0 3033 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_33 3228 760) (Block.part data22_34 0 3133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 3228 760 (by decide +kernel)) (Block.ok.part holds22_34 0 3133 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_32 3348 640) (Block.part data22_33 0 3228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 3348 640 (by decide +kernel)) (Block.ok.part holds22_33 0 3228 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_31 3325 664) (Block.part data22_32 0 3348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 3325 664 (by decide +kernel)) (Block.ok.part holds22_32 0 3348 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_30 3367 621) (Block.part data22_31 0 3325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 3367 621 (by decide +kernel)) (Block.ok.part holds22_31 0 3325 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_29 3475 513) (Block.part data22_30 0 3367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 3475 513 (by decide +kernel)) (Block.ok.part holds22_30 0 3367 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_28 3575 413) (Block.part data22_29 0 3475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 3575 413 (by decide +kernel)) (Block.ok.part holds22_29 0 3475 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_27 3703 286) (Block.part data22_28 0 3575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 3703 286 (by decide +kernel)) (Block.ok.part holds22_28 0 3575 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_26 3923 65) (Block.part data22_27 0 3703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 3923 65 (by decide +kernel)) (Block.ok.part holds22_27 0 3703 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.part data22_26 64 3859)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_26 64 3859 (by decide +kernel))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_25 222 3766) (Block.part data22_26 0 64))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 222 3766 (by decide +kernel)) (Block.ok.part holds22_26 0 64 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_24 376 3613) (Block.part data22_25 0 222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 376 3613 (by decide +kernel)) (Block.ok.part holds22_25 0 222 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_23 568 3420) (Block.part data22_24 0 376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 568 3420 (by decide +kernel)) (Block.ok.part holds22_24 0 376 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_22 682 3306) (Block.part data22_23 0 568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 682 3306 (by decide +kernel)) (Block.ok.part holds22_23 0 568 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_21 719 3270) (Block.part data22_22 0 682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 719 3270 (by decide +kernel)) (Block.ok.part holds22_22 0 682 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_20 745 3243) (Block.part data22_21 0 719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 745 3243 (by decide +kernel)) (Block.ok.part holds22_21 0 719 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_19 852 3136) (Block.part data22_20 0 745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 852 3136 (by decide +kernel)) (Block.ok.part holds22_20 0 745 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_18 967 3022) (Block.part data22_19 0 852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 967 3022 (by decide +kernel)) (Block.ok.part holds22_19 0 852 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_17 1075 2913) (Block.part data22_18 0 967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 1075 2913 (by decide +kernel)) (Block.ok.part holds22_18 0 967 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_16 1151 2837) (Block.part data22_17 0 1075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 1151 2837 (by decide +kernel)) (Block.ok.part holds22_17 0 1075 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_15 1133 2856) (Block.part data22_16 0 1151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 1133 2856 (by decide +kernel)) (Block.ok.part holds22_16 0 1151 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_14 1065 2923) (Block.part data22_15 0 1133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 1065 2923 (by decide +kernel)) (Block.ok.part holds22_15 0 1133 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_13 987 3001) (Block.part data22_14 0 1065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 987 3001 (by decide +kernel)) (Block.ok.part holds22_14 0 1065 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_12 786 3203) (Block.part data22_13 0 987))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 786 3203 (by decide +kernel)) (Block.ok.part holds22_13 0 987 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_11 701 3287) (Block.part data22_12 0 786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 701 3287 (by decide +kernel)) (Block.ok.part holds22_12 0 786 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_10 542 3446) (Block.part data22_11 0 701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 542 3446 (by decide +kernel)) (Block.ok.part holds22_11 0 701 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_9 392 3597) (Block.part data22_10 0 542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 392 3597 (by decide +kernel)) (Block.ok.part holds22_10 0 542 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_8 404 3584) (Block.part data22_9 0 392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 404 3584 (by decide +kernel)) (Block.ok.part holds22_9 0 392 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_7 422 3566) (Block.part data22_8 0 404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 422 3566 (by decide +kernel)) (Block.ok.part holds22_8 0 404 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_6 399 3590) (Block.part data22_7 0 422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 399 3590 (by decide +kernel)) (Block.ok.part holds22_7 0 422 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_5 412 3576) (Block.part data22_6 0 399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 412 3576 (by decide +kernel)) (Block.ok.part holds22_6 0 399 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_4 429 3559) (Block.part data22_5 0 412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 429 3559 (by decide +kernel)) (Block.ok.part holds22_5 0 412 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_3 342 3647) (Block.part data22_4 0 429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 342 3647 (by decide +kernel)) (Block.ok.part holds22_4 0 429 (by decide +kernel)))
