module

public import PeakReview.Proofs.Edge16S048.Part00041

/-! Terminal root 16. The kernel checks every transition on 166,121 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S048
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.part data22_18 390 3164)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_18 390 3164 (by decide +kernel))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_17 1252 2688) (Block.part data22_18 0 390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 1252 2688 (by decide +kernel)) (Block.ok.part holds22_18 0 390 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_16 2071 1869) (Block.part data22_17 0 1252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 2071 1869 (by decide +kernel)) (Block.ok.part holds22_17 0 1252 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_15 2921 1020) (Block.part data22_16 0 2071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 2921 1020 (by decide +kernel)) (Block.ok.part holds22_16 0 2071 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_14 3595 345) (Block.part data22_15 0 2921))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 3595 345 (by decide +kernel)) (Block.ok.part holds22_15 0 2921 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.part data22_14 480 3115)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_14 480 3115 (by decide +kernel))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_13 1466 2474) (Block.part data22_14 0 480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 1466 2474 (by decide +kernel)) (Block.ok.part holds22_14 0 480 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_12 2249 1691) (Block.part data22_13 0 1466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 2249 1691 (by decide +kernel)) (Block.ok.part holds22_13 0 1466 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_11 3086 854) (Block.part data22_12 0 2249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 3086 854 (by decide +kernel)) (Block.ok.part holds22_12 0 2249 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_10 3850 91) (Block.part data22_11 0 3086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 3850 91 (by decide +kernel)) (Block.ok.part holds22_11 0 3086 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.part data22_10 596 3254)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_10 596 3254 (by decide +kernel))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_9 1288 2652) (Block.part data22_10 0 596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1288 2652 (by decide +kernel)) (Block.ok.part holds22_10 0 596 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_8 1766 2174) (Block.part data22_9 0 1288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1766 2174 (by decide +kernel)) (Block.ok.part holds22_9 0 1288 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_7 2231 1709) (Block.part data22_8 0 1766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2231 1709 (by decide +kernel)) (Block.ok.part holds22_8 0 1766 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_6 2936 1004) (Block.part data22_7 0 2231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 2936 1004 (by decide +kernel)) (Block.ok.part holds22_7 0 2231 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_5 3712 229) (Block.part data22_6 0 2936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 3712 229 (by decide +kernel)) (Block.ok.part holds22_6 0 2936 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.part data22_5 392 3320)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_5 392 3320 (by decide +kernel))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 1078 2862) (Block.part data22_5 0 392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1078 2862 (by decide +kernel)) (Block.ok.part holds22_5 0 392 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 1646 2294) (Block.part data22_4 0 1078))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1646 2294 (by decide +kernel)) (Block.ok.part holds22_4 0 1078 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 2273 1667) (Block.part data22_3 0 1646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2273 1667 (by decide +kernel)) (Block.ok.part holds22_3 0 1646 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2886 1054) (Block.part data22_2 0 2273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2886 1054 (by decide +kernel)) (Block.ok.part holds22_2 0 2273 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3435 505) (Block.part data22_1 0 2886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3435 505 (by decide +kernel)) (Block.ok.part holds22_1 0 2886 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3435)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3435 (by decide +kernel))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.part data21_36 825 3141)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_36 825 3141 (by decide +kernel))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_35 1544 2421) (Block.part data21_36 0 825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 1544 2421 (by decide +kernel)) (Block.ok.part holds21_36 0 825 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_34 2157 1809) (Block.part data21_35 0 1544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 2157 1809 (by decide +kernel)) (Block.ok.part holds21_35 0 1544 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_33 2662 1303) (Block.part data21_34 0 2157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 2662 1303 (by decide +kernel)) (Block.ok.part holds21_34 0 2157 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_32 3187 779) (Block.part data21_33 0 2662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 3187 779 (by decide +kernel)) (Block.ok.part holds21_33 0 2662 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_31 3675 290) (Block.part data21_32 0 3187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 3675 290 (by decide +kernel)) (Block.ok.part holds21_32 0 3187 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.part data21_31 320 3355)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_31 320 3355 (by decide +kernel))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_30 1112 2854) (Block.part data21_31 0 320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 1112 2854 (by decide +kernel)) (Block.ok.part holds21_31 0 320 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_29 1742 2223) (Block.part data21_30 0 1112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 1742 2223 (by decide +kernel)) (Block.ok.part holds21_30 0 1112 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_28 2465 1500) (Block.part data21_29 0 1742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 2465 1500 (by decide +kernel)) (Block.ok.part holds21_29 0 1742 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_27 3061 905) (Block.part data21_28 0 2465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 3061 905 (by decide +kernel)) (Block.ok.part holds21_28 0 2465 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_26 3748 217) (Block.part data21_27 0 3061))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 3748 217 (by decide +kernel)) (Block.ok.part holds21_27 0 3061 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.part data21_26 656 3092)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_26 656 3092 (by decide +kernel))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_25 1503 2463) (Block.part data21_26 0 656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 1503 2463 (by decide +kernel)) (Block.ok.part holds21_26 0 656 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_24 2413 1552) (Block.part data21_25 0 1503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 2413 1552 (by decide +kernel)) (Block.ok.part holds21_25 0 1503 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_23 3321 645) (Block.part data21_24 0 2413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 3321 645 (by decide +kernel)) (Block.ok.part holds21_24 0 2413 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.part data21_23 187 3134)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_23 187 3134 (by decide +kernel))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_22 992 2973) (Block.part data21_23 0 187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 992 2973 (by decide +kernel)) (Block.ok.part holds21_23 0 187 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_21 1760 2205) (Block.part data21_22 0 992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 1760 2205 (by decide +kernel)) (Block.ok.part holds21_22 0 992 (by decide +kernel)))
