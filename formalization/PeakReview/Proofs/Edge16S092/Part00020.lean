module

public import PeakReview.Proofs.Edge16S092.Part00013

/-! Terminal root 16. The kernel checks every transition on 166,772 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_7 2633 1369) (Block.part data25_8 0 2217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 2633 1369 (by decide +kernel)) (Block.ok.part holds25_8 0 2217 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_6 3448 554) (Block.part data25_7 0 2633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 3448 554 (by decide +kernel)) (Block.ok.part holds25_7 0 2633 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.part data25_6 192 3256)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_6 192 3256 (by decide +kernel))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_5 1012 2989) (Block.part data25_6 0 192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 1012 2989 (by decide +kernel)) (Block.ok.part holds25_6 0 192 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_4 1968 2034) (Block.part data25_5 0 1012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 1968 2034 (by decide +kernel)) (Block.ok.part holds25_5 0 1012 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_3 2323 1679) (Block.part data25_4 0 1968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 2323 1679 (by decide +kernel)) (Block.ok.part holds25_4 0 1968 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 2874 1127) (Block.part data25_3 0 2323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 2874 1127 (by decide +kernel)) (Block.ok.part holds25_3 0 2323 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 3251 751) (Block.part data25_2 0 2874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 3251 751 (by decide +kernel)) (Block.ok.part holds25_2 0 2874 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 3413 588) (Block.part data25_1 0 3251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 3413 588 (by decide +kernel)) (Block.ok.part holds25_1 0 3251 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 3413)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 3413 (by decide +kernel))

theorem holds23_50 : Block.ok 16 data23_50 :=
  Block.pass (b := (Block.add (Block.part data24_46 3730 261) data24_47)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_46 3730 261 (by decide +kernel)) holds24_47)

theorem holds23_49 : Block.ok 16 data23_49 :=
  Block.pass (b := (Block.add (Block.part data24_45 3519 471) (Block.part data24_46 0 3730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_45 3519 471 (by decide +kernel)) (Block.ok.part holds24_46 0 3730 (by decide +kernel)))

theorem holds23_48 : Block.ok 16 data23_48 :=
  Block.pass (b := (Block.add (Block.part data24_44 3286 705) (Block.part data24_45 0 3519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_44 3286 705 (by decide +kernel)) (Block.ok.part holds24_45 0 3519 (by decide +kernel)))

theorem holds23_47 : Block.ok 16 data23_47 :=
  Block.pass (b := (Block.add (Block.part data24_43 3016 974) (Block.part data24_44 0 3286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_43 3016 974 (by decide +kernel)) (Block.ok.part holds24_44 0 3286 (by decide +kernel)))

theorem holds23_46 : Block.ok 16 data23_46 :=
  Block.pass (b := (Block.add (Block.part data24_42 2803 1188) (Block.part data24_43 0 3016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_42 2803 1188 (by decide +kernel)) (Block.ok.part holds24_43 0 3016 (by decide +kernel)))

theorem holds23_45 : Block.ok 16 data23_45 :=
  Block.pass (b := (Block.add (Block.part data24_41 2536 1454) (Block.part data24_42 0 2803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_41 2536 1454 (by decide +kernel)) (Block.ok.part holds24_42 0 2803 (by decide +kernel)))

theorem holds23_44 : Block.ok 16 data23_44 :=
  Block.pass (b := (Block.add (Block.part data24_40 2203 1788) (Block.part data24_41 0 2536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_40 2203 1788 (by decide +kernel)) (Block.ok.part holds24_41 0 2536 (by decide +kernel)))

theorem holds23_43 : Block.ok 16 data23_43 :=
  Block.pass (b := (Block.add (Block.part data24_39 2153 1837) (Block.part data24_40 0 2203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_39 2153 1837 (by decide +kernel)) (Block.ok.part holds24_40 0 2203 (by decide +kernel)))

theorem holds23_42 : Block.ok 16 data23_42 :=
  Block.pass (b := (Block.add (Block.part data24_38 2105 1886) (Block.part data24_39 0 2153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_38 2105 1886 (by decide +kernel)) (Block.ok.part holds24_39 0 2153 (by decide +kernel)))

theorem holds23_41 : Block.ok 16 data23_41 :=
  Block.pass (b := (Block.add (Block.part data24_37 2128 1862) (Block.part data24_38 0 2105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_37 2128 1862 (by decide +kernel)) (Block.ok.part holds24_38 0 2105 (by decide +kernel)))

theorem holds23_40 : Block.ok 16 data23_40 :=
  Block.pass (b := (Block.add (Block.part data24_36 2151 1840) (Block.part data24_37 0 2128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_36 2151 1840 (by decide +kernel)) (Block.ok.part holds24_37 0 2128 (by decide +kernel)))

theorem holds23_39 : Block.ok 16 data23_39 :=
  Block.pass (b := (Block.add (Block.part data24_35 2389 1601) (Block.part data24_36 0 2151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_35 2389 1601 (by decide +kernel)) (Block.ok.part holds24_36 0 2151 (by decide +kernel)))

theorem holds23_38 : Block.ok 16 data23_38 :=
  Block.pass (b := (Block.add (Block.part data24_34 2567 1424) (Block.part data24_35 0 2389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_34 2567 1424 (by decide +kernel)) (Block.ok.part holds24_35 0 2389 (by decide +kernel)))

theorem holds23_37 : Block.ok 16 data23_37 :=
  Block.pass (b := (Block.add (Block.part data24_33 2873 1117) (Block.part data24_34 0 2567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_33 2873 1117 (by decide +kernel)) (Block.ok.part holds24_34 0 2567 (by decide +kernel)))

theorem holds23_36 : Block.ok 16 data23_36 :=
  Block.pass (b := (Block.add (Block.part data24_32 2967 1024) (Block.part data24_33 0 2873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_32 2967 1024 (by decide +kernel)) (Block.ok.part holds24_33 0 2873 (by decide +kernel)))

theorem holds23_35 : Block.ok 16 data23_35 :=
  Block.pass (b := (Block.add (Block.part data24_31 3057 933) (Block.part data24_32 0 2967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_31 3057 933 (by decide +kernel)) (Block.ok.part holds24_32 0 2967 (by decide +kernel)))

theorem holds23_34 : Block.ok 16 data23_34 :=
  Block.pass (b := (Block.add (Block.part data24_30 2919 1072) (Block.part data24_31 0 3057))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_30 2919 1072 (by decide +kernel)) (Block.ok.part holds24_31 0 3057 (by decide +kernel)))

theorem holds23_33 : Block.ok 16 data23_33 :=
  Block.pass (b := (Block.add (Block.part data24_29 2815 1175) (Block.part data24_30 0 2919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_29 2815 1175 (by decide +kernel)) (Block.ok.part holds24_30 0 2919 (by decide +kernel)))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.add (Block.part data24_28 2845 1146) (Block.part data24_29 0 2815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_28 2845 1146 (by decide +kernel)) (Block.ok.part holds24_29 0 2815 (by decide +kernel)))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part data24_27 2973 1017) (Block.part data24_28 0 2845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_27 2973 1017 (by decide +kernel)) (Block.ok.part holds24_28 0 2845 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part data24_26 3140 851) (Block.part data24_27 0 2973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_26 3140 851 (by decide +kernel)) (Block.ok.part holds24_27 0 2973 (by decide +kernel)))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part data24_25 3165 825) (Block.part data24_26 0 3140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 3165 825 (by decide +kernel)) (Block.ok.part holds24_26 0 3140 (by decide +kernel)))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part data24_24 3098 893) (Block.part data24_25 0 3165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 3098 893 (by decide +kernel)) (Block.ok.part holds24_25 0 3165 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_23 2803 1188) (Block.part data24_24 0 3098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 2803 1188 (by decide +kernel)) (Block.ok.part holds24_24 0 3098 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part data24_22 2668 1322) (Block.part data24_23 0 2803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 2668 1322 (by decide +kernel)) (Block.ok.part holds24_23 0 2803 (by decide +kernel)))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_21 2697 1294) (Block.part data24_22 0 2668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 2697 1294 (by decide +kernel)) (Block.ok.part holds24_22 0 2668 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_20 2715 1275) (Block.part data24_21 0 2697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 2715 1275 (by decide +kernel)) (Block.ok.part holds24_21 0 2697 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_19 2845 1146) (Block.part data24_20 0 2715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 2845 1146 (by decide +kernel)) (Block.ok.part holds24_20 0 2715 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_18 2829 1161) (Block.part data24_19 0 2845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 2829 1161 (by decide +kernel)) (Block.ok.part holds24_19 0 2845 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_17 2754 1237) (Block.part data24_18 0 2829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 2754 1237 (by decide +kernel)) (Block.ok.part holds24_18 0 2829 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_16 2869 1121) (Block.part data24_17 0 2754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 2869 1121 (by decide +kernel)) (Block.ok.part holds24_17 0 2754 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_15 3009 982) (Block.part data24_16 0 2869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 3009 982 (by decide +kernel)) (Block.ok.part holds24_16 0 2869 (by decide +kernel)))
