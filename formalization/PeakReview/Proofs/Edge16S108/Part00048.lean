module

public import PeakReview.Proofs.Edge16S108.Part00041

/-! Terminal root 16. The kernel checks every transition on 168,232 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S108
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_30 2190 1836) (Block.part data21_31 0 1178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 2190 1836 (by decide +kernel)) (Block.ok.part holds21_31 0 1178 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_29 3169 857) (Block.part data21_30 0 2190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 3169 857 (by decide +kernel)) (Block.ok.part holds21_30 0 2190 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.part data21_29 39 3130)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_29 39 3130 (by decide +kernel))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_28 770 3255) (Block.part data21_29 0 39))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 770 3255 (by decide +kernel)) (Block.ok.part holds21_29 0 39 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_27 1568 2458) (Block.part data21_28 0 770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 1568 2458 (by decide +kernel)) (Block.ok.part holds21_28 0 770 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_26 2360 1666) (Block.part data21_27 0 1568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 2360 1666 (by decide +kernel)) (Block.ok.part holds21_27 0 1568 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_25 3021 1005) (Block.part data21_26 0 2360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 3021 1005 (by decide +kernel)) (Block.ok.part holds21_26 0 2360 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_24 3693 333) (Block.part data21_25 0 3021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 3693 333 (by decide +kernel)) (Block.ok.part holds21_25 0 3021 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.part data21_24 243 3450)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_24 243 3450 (by decide +kernel))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_23 884 3142) (Block.part data21_24 0 243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 884 3142 (by decide +kernel)) (Block.ok.part holds21_24 0 243 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_22 1617 2408) (Block.part data21_23 0 884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 1617 2408 (by decide +kernel)) (Block.ok.part holds21_23 0 884 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_21 2355 1671) (Block.part data21_22 0 1617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 2355 1671 (by decide +kernel)) (Block.ok.part holds21_22 0 1617 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_20 3199 827) (Block.part data21_21 0 2355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 3199 827 (by decide +kernel)) (Block.ok.part holds21_21 0 2355 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.part data21_20 165 3034)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_20 165 3034 (by decide +kernel))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_19 1177 2849) (Block.part data21_20 0 165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 1177 2849 (by decide +kernel)) (Block.ok.part holds21_20 0 165 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_18 1857 2169) (Block.part data21_19 0 1177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 1857 2169 (by decide +kernel)) (Block.ok.part holds21_19 0 1177 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_17 2556 1470) (Block.part data21_18 0 1857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 2556 1470 (by decide +kernel)) (Block.ok.part holds21_18 0 1857 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_16 3280 745) (Block.part data21_17 0 2556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 3280 745 (by decide +kernel)) (Block.ok.part holds21_17 0 2556 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_15 3936 90) (Block.part data21_16 0 3280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 3936 90 (by decide +kernel)) (Block.ok.part holds21_16 0 3280 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.part data21_15 343 3593)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_15 343 3593 (by decide +kernel))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_14 958 3068) (Block.part data21_15 0 343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 958 3068 (by decide +kernel)) (Block.ok.part holds21_15 0 343 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_13 1497 2529) (Block.part data21_14 0 958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 1497 2529 (by decide +kernel)) (Block.ok.part holds21_14 0 958 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_12 1766 2260) (Block.part data21_13 0 1497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 1766 2260 (by decide +kernel)) (Block.ok.part holds21_13 0 1497 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_11 2020 2005) (Block.part data21_12 0 1766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2020 2005 (by decide +kernel)) (Block.ok.part holds21_12 0 1766 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_10 2248 1778) (Block.part data21_11 0 2020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2248 1778 (by decide +kernel)) (Block.ok.part holds21_11 0 2020 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_9 2604 1422) (Block.part data21_10 0 2248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2604 1422 (by decide +kernel)) (Block.ok.part holds21_10 0 2248 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_8 2818 1208) (Block.part data21_9 0 2604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 2818 1208 (by decide +kernel)) (Block.ok.part holds21_9 0 2604 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_7 3045 981) (Block.part data21_8 0 2818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 3045 981 (by decide +kernel)) (Block.ok.part holds21_8 0 2818 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 3337 689) (Block.part data21_7 0 3045))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3337 689 (by decide +kernel)) (Block.ok.part holds21_7 0 3045 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 3720 305) (Block.part data21_6 0 3337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3720 305 (by decide +kernel)) (Block.ok.part holds21_6 0 3337 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 3865 161) (Block.part data21_5 0 3720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3865 161 (by decide +kernel)) (Block.ok.part holds21_5 0 3720 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 3950 76) (Block.part data21_4 0 3865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3950 76 (by decide +kernel)) (Block.ok.part holds21_4 0 3865 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.part data21_3 184 3766)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 184 3766 (by decide +kernel))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_2 158 3868) (Block.part data21_3 0 184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 158 3868 (by decide +kernel)) (Block.ok.part holds21_3 0 184 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 94 3932) (Block.part data21_2 0 158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 94 3932 (by decide +kernel)) (Block.ok.part holds21_2 0 158 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 94))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 94 (by decide +kernel)))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.part data20_54 1138 2869)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_54 1138 2869 (by decide +kernel))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_53 2259 1748) (Block.part data20_54 0 1138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 2259 1748 (by decide +kernel)) (Block.ok.part holds20_54 0 1138 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part data20_52 3282 724) (Block.part data20_53 0 2259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 3282 724 (by decide +kernel)) (Block.ok.part holds20_53 0 2259 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.part data20_52 170 3112)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_52 170 3112 (by decide +kernel))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_51 961 3046) (Block.part data20_52 0 170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 961 3046 (by decide +kernel)) (Block.ok.part holds20_52 0 170 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_50 1632 2375) (Block.part data20_51 0 961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 1632 2375 (by decide +kernel)) (Block.ok.part holds20_51 0 961 (by decide +kernel)))
