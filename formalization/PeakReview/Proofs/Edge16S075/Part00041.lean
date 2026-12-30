module

public import PeakReview.Proofs.Edge16S075.Part00034

/-! Terminal root 16. The kernel checks every transition on 168,103 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_40 3430 567) (Block.part data21_41 0 3288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 3430 567 (by decide +kernel)) (Block.ok.part holds21_41 0 3288 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_39 3715 283) (Block.part data21_40 0 3430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 3715 283 (by decide +kernel)) (Block.ok.part holds21_40 0 3430 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.part data21_39 8 3707)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_39 8 3707 (by decide +kernel))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_38 290 3707) (Block.part data21_39 0 8))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 290 3707 (by decide +kernel)) (Block.ok.part holds21_39 0 8 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_37 534 3463) (Block.part data21_38 0 290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 534 3463 (by decide +kernel)) (Block.ok.part holds21_38 0 290 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_36 873 3124) (Block.part data21_37 0 534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 873 3124 (by decide +kernel)) (Block.ok.part holds21_37 0 534 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_35 1261 2736) (Block.part data21_36 0 873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 1261 2736 (by decide +kernel)) (Block.ok.part holds21_36 0 873 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_34 1597 2400) (Block.part data21_35 0 1261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 1597 2400 (by decide +kernel)) (Block.ok.part holds21_35 0 1261 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_33 1972 2025) (Block.part data21_34 0 1597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 1972 2025 (by decide +kernel)) (Block.ok.part holds21_34 0 1597 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_32 2308 1690) (Block.part data21_33 0 1972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 2308 1690 (by decide +kernel)) (Block.ok.part holds21_33 0 1972 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_31 2629 1368) (Block.part data21_32 0 2308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 2629 1368 (by decide +kernel)) (Block.ok.part holds21_32 0 2308 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_30 2897 1100) (Block.part data21_31 0 2629))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 2897 1100 (by decide +kernel)) (Block.ok.part holds21_31 0 2629 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_29 3335 662) (Block.part data21_30 0 2897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 3335 662 (by decide +kernel)) (Block.ok.part holds21_30 0 2897 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_28 3855 142) (Block.part data21_29 0 3335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 3855 142 (by decide +kernel)) (Block.ok.part holds21_29 0 3335 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.part data21_28 280 3575)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_28 280 3575 (by decide +kernel))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_27 669 3328) (Block.part data21_28 0 280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 669 3328 (by decide +kernel)) (Block.ok.part holds21_28 0 280 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_26 1121 2877) (Block.part data21_27 0 669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 1121 2877 (by decide +kernel)) (Block.ok.part holds21_27 0 669 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_25 1625 2372) (Block.part data21_26 0 1121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 1625 2372 (by decide +kernel)) (Block.ok.part holds21_26 0 1121 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_24 2101 1896) (Block.part data21_25 0 1625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 2101 1896 (by decide +kernel)) (Block.ok.part holds21_25 0 1625 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_23 2458 1539) (Block.part data21_24 0 2101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 2458 1539 (by decide +kernel)) (Block.ok.part holds21_24 0 2101 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_22 2740 1257) (Block.part data21_23 0 2458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 2740 1257 (by decide +kernel)) (Block.ok.part holds21_23 0 2458 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_21 3093 904) (Block.part data21_22 0 2740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 3093 904 (by decide +kernel)) (Block.ok.part holds21_22 0 2740 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_20 3476 521) (Block.part data21_21 0 3093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 3476 521 (by decide +kernel)) (Block.ok.part holds21_21 0 3093 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_19 3957 41) (Block.part data21_20 0 3476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 3957 41 (by decide +kernel)) (Block.ok.part holds21_20 0 3476 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.part data21_19 300 3657)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_19 300 3657 (by decide +kernel))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_18 563 3434) (Block.part data21_19 0 300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 563 3434 (by decide +kernel)) (Block.ok.part holds21_19 0 300 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_17 736 3261) (Block.part data21_18 0 563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 736 3261 (by decide +kernel)) (Block.ok.part holds21_18 0 563 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_16 1036 2961) (Block.part data21_17 0 736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 1036 2961 (by decide +kernel)) (Block.ok.part holds21_17 0 736 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_15 1433 2564) (Block.part data21_16 0 1036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 1433 2564 (by decide +kernel)) (Block.ok.part holds21_16 0 1036 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_14 1788 2209) (Block.part data21_15 0 1433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 1788 2209 (by decide +kernel)) (Block.ok.part holds21_15 0 1433 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_13 2129 1869) (Block.part data21_14 0 1788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2129 1869 (by decide +kernel)) (Block.ok.part holds21_14 0 1788 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_12 2519 1478) (Block.part data21_13 0 2129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 2519 1478 (by decide +kernel)) (Block.ok.part holds21_13 0 2129 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_11 2672 1325) (Block.part data21_12 0 2519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2672 1325 (by decide +kernel)) (Block.ok.part holds21_12 0 2519 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_10 2774 1223) (Block.part data21_11 0 2672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2774 1223 (by decide +kernel)) (Block.ok.part holds21_11 0 2672 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_9 2790 1207) (Block.part data21_10 0 2774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2790 1207 (by decide +kernel)) (Block.ok.part holds21_10 0 2774 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_8 2894 1103) (Block.part data21_9 0 2790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 2894 1103 (by decide +kernel)) (Block.ok.part holds21_9 0 2790 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_7 3057 940) (Block.part data21_8 0 2894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 3057 940 (by decide +kernel)) (Block.ok.part holds21_8 0 2894 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 3187 811) (Block.part data21_7 0 3057))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3187 811 (by decide +kernel)) (Block.ok.part holds21_7 0 3057 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 3377 620) (Block.part data21_6 0 3187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3377 620 (by decide +kernel)) (Block.ok.part holds21_6 0 3187 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 3642 355) (Block.part data21_5 0 3377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3642 355 (by decide +kernel)) (Block.ok.part holds21_5 0 3377 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 3929 68) (Block.part data21_4 0 3642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3929 68 (by decide +kernel)) (Block.ok.part holds21_4 0 3642 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.part data21_3 136 3793)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 136 3793 (by decide +kernel))
