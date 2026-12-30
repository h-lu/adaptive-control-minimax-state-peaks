module

public import PeakReview.Proofs.Edge16S023.Part00027

/-! Terminal root 16. The kernel checks every transition on 168,448 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part data22_41 1582 2433) (Block.part data22_42 0 1223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_41 1582 2433 (by decide +kernel)) (Block.ok.part holds22_42 0 1223 (by decide +kernel)))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part data22_40 1752 2264) (Block.part data22_41 0 1582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_40 1752 2264 (by decide +kernel)) (Block.ok.part holds22_41 0 1582 (by decide +kernel)))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_39 1922 2093) (Block.part data22_40 0 1752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_39 1922 2093 (by decide +kernel)) (Block.ok.part holds22_40 0 1752 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_38 2176 1840) (Block.part data22_39 0 1922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 2176 1840 (by decide +kernel)) (Block.ok.part holds22_39 0 1922 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_37 2424 1591) (Block.part data22_38 0 2176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 2424 1591 (by decide +kernel)) (Block.ok.part holds22_38 0 2176 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_36 2630 1385) (Block.part data22_37 0 2424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 2630 1385 (by decide +kernel)) (Block.ok.part holds22_37 0 2424 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_35 2871 1145) (Block.part data22_36 0 2630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 2871 1145 (by decide +kernel)) (Block.ok.part holds22_36 0 2630 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_34 3046 969) (Block.part data22_35 0 2871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 3046 969 (by decide +kernel)) (Block.ok.part holds22_35 0 2871 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_33 3073 943) (Block.part data22_34 0 3046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 3073 943 (by decide +kernel)) (Block.ok.part holds22_34 0 3046 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_32 3037 978) (Block.part data22_33 0 3073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 3037 978 (by decide +kernel)) (Block.ok.part holds22_33 0 3073 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_31 2873 1142) (Block.part data22_32 0 3037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 2873 1142 (by decide +kernel)) (Block.ok.part holds22_32 0 3037 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_30 2826 1190) (Block.part data22_31 0 2873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 2826 1190 (by decide +kernel)) (Block.ok.part holds22_31 0 2873 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_29 3001 1014) (Block.part data22_30 0 2826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 3001 1014 (by decide +kernel)) (Block.ok.part holds22_30 0 2826 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_28 3396 620) (Block.part data22_29 0 3001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 3396 620 (by decide +kernel)) (Block.ok.part holds22_29 0 3001 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_27 3784 231) (Block.part data22_28 0 3396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 3784 231 (by decide +kernel)) (Block.ok.part holds22_28 0 3396 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_26 3960 56) (Block.part data22_27 0 3784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 3960 56 (by decide +kernel)) (Block.ok.part holds22_27 0 3784 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.part data22_26 158 3802)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_26 158 3802 (by decide +kernel))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_25 414 3601) (Block.part data22_26 0 158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 414 3601 (by decide +kernel)) (Block.ok.part holds22_26 0 158 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_24 684 3331) (Block.part data22_25 0 414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 684 3331 (by decide +kernel)) (Block.ok.part holds22_25 0 414 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_23 1027 2989) (Block.part data22_24 0 684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 1027 2989 (by decide +kernel)) (Block.ok.part holds22_24 0 684 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_22 1272 2743) (Block.part data22_23 0 1027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 1272 2743 (by decide +kernel)) (Block.ok.part holds22_23 0 1027 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_21 1485 2531) (Block.part data22_22 0 1272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 1485 2531 (by decide +kernel)) (Block.ok.part holds22_22 0 1272 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_20 1819 2196) (Block.part data22_21 0 1485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 1819 2196 (by decide +kernel)) (Block.ok.part holds22_21 0 1485 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_19 2081 1935) (Block.part data22_20 0 1819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 2081 1935 (by decide +kernel)) (Block.ok.part holds22_20 0 1819 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_18 2282 1733) (Block.part data22_19 0 2081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 2282 1733 (by decide +kernel)) (Block.ok.part holds22_19 0 2081 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_17 2555 1460) (Block.part data22_18 0 2282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 2555 1460 (by decide +kernel)) (Block.ok.part holds22_18 0 2282 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_16 2815 1201) (Block.part data22_17 0 2555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 2815 1201 (by decide +kernel)) (Block.ok.part holds22_17 0 2555 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_15 2993 1022) (Block.part data22_16 0 2815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 2993 1022 (by decide +kernel)) (Block.ok.part holds22_16 0 2815 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_14 3306 710) (Block.part data22_15 0 2993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 3306 710 (by decide +kernel)) (Block.ok.part holds22_15 0 2993 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_13 3653 362) (Block.part data22_14 0 3306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 3653 362 (by decide +kernel)) (Block.ok.part holds22_14 0 3306 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_12 4003 12) (Block.part data22_13 0 3653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 4003 12 (by decide +kernel)) (Block.ok.part holds22_13 0 3653 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.part data22_12 469 3534)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_12 469 3534 (by decide +kernel))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_11 870 3146) (Block.part data22_12 0 469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 870 3146 (by decide +kernel)) (Block.ok.part holds22_12 0 469 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_10 1215 2800) (Block.part data22_11 0 870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 1215 2800 (by decide +kernel)) (Block.ok.part holds22_11 0 870 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_9 1526 2490) (Block.part data22_10 0 1215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1526 2490 (by decide +kernel)) (Block.ok.part holds22_10 0 1215 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_8 1901 2114) (Block.part data22_9 0 1526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1901 2114 (by decide +kernel)) (Block.ok.part holds22_9 0 1526 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_7 2285 1731) (Block.part data22_8 0 1901))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2285 1731 (by decide +kernel)) (Block.ok.part holds22_8 0 1901 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 2612 1403) (Block.part data22_7 0 2285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 2612 1403 (by decide +kernel)) (Block.ok.part holds22_7 0 2285 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 2917 1098) (Block.part data22_6 0 2612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2917 1098 (by decide +kernel)) (Block.ok.part holds22_6 0 2612 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 3066 950) (Block.part data22_5 0 2917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3066 950 (by decide +kernel)) (Block.ok.part holds22_5 0 2917 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 3211 804) (Block.part data22_4 0 3066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3211 804 (by decide +kernel)) (Block.ok.part holds22_4 0 3066 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 3351 665) (Block.part data22_3 0 3211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3351 665 (by decide +kernel)) (Block.ok.part holds22_3 0 3211 (by decide +kernel)))
