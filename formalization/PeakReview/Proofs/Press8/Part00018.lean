module

public import PeakReview.Proofs.Press8.Part00012

/-! Terminal root 8. The kernel checks every transition on 146,526 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds44_26 : Block.ok 8 data44_26 :=
  Block.pass (b := (Block.add (Block.part data45_20 987 3065) (Block.part data45_21 0 324))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_20 987 3065 (by decide +kernel)) (Block.ok.part holds45_21 0 324 (by decide +kernel)))

theorem holds44_25 : Block.ok 8 data44_25 :=
  Block.pass (b := (Block.add (Block.part data45_19 1278 2774) (Block.part data45_20 0 987))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_19 1278 2774 (by decide +kernel)) (Block.ok.part holds45_20 0 987 (by decide +kernel)))

theorem holds44_24 : Block.ok 8 data44_24 :=
  Block.pass (b := (Block.add (Block.part data45_18 1719 2333) (Block.part data45_19 0 1278))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_18 1719 2333 (by decide +kernel)) (Block.ok.part holds45_19 0 1278 (by decide +kernel)))

theorem holds44_23 : Block.ok 8 data44_23 :=
  Block.pass (b := (Block.add (Block.part data45_17 2472 1580) (Block.part data45_18 0 1719))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_17 2472 1580 (by decide +kernel)) (Block.ok.part holds45_18 0 1719 (by decide +kernel)))

theorem holds44_22 : Block.ok 8 data44_22 :=
  Block.pass (b := (Block.add (Block.part data45_16 3321 731) (Block.part data45_17 0 2472))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_16 3321 731 (by decide +kernel)) (Block.ok.part holds45_17 0 2472 (by decide +kernel)))

theorem holds44_21 : Block.ok 8 data44_21 :=
  Block.pass (b := (Block.part data45_16 29 3292)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds45_16 29 3292 (by decide +kernel))

theorem holds44_20 : Block.ok 8 data44_20 :=
  Block.pass (b := (Block.add (Block.part data45_15 789 3262) (Block.part data45_16 0 29))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_15 789 3262 (by decide +kernel)) (Block.ok.part holds45_16 0 29 (by decide +kernel)))

theorem holds44_19 : Block.ok 8 data44_19 :=
  Block.pass (b := (Block.add (Block.part data45_14 1688 2364) (Block.part data45_15 0 789))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_14 1688 2364 (by decide +kernel)) (Block.ok.part holds45_15 0 789 (by decide +kernel)))

theorem holds44_18 : Block.ok 8 data44_18 :=
  Block.pass (b := (Block.add (Block.part data45_13 3097 955) (Block.part data45_14 0 1688))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_13 3097 955 (by decide +kernel)) (Block.ok.part holds45_14 0 1688 (by decide +kernel)))

theorem holds44_17 : Block.ok 8 data44_17 :=
  Block.pass (b := (Block.part data45_13 42 3055)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds45_13 42 3055 (by decide +kernel))

theorem holds44_16 : Block.ok 8 data44_16 :=
  Block.pass (b := (Block.add (Block.part data45_12 803 3249) (Block.part data45_13 0 42))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_12 803 3249 (by decide +kernel)) (Block.ok.part holds45_13 0 42 (by decide +kernel)))

theorem holds44_15 : Block.ok 8 data44_15 :=
  Block.pass (b := (Block.add (Block.part data45_11 1229 2823) (Block.part data45_12 0 803))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_11 1229 2823 (by decide +kernel)) (Block.ok.part holds45_12 0 803 (by decide +kernel)))

theorem holds44_14 : Block.ok 8 data44_14 :=
  Block.pass (b := (Block.add (Block.part data45_10 1801 2251) (Block.part data45_11 0 1229))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_10 1801 2251 (by decide +kernel)) (Block.ok.part holds45_11 0 1229 (by decide +kernel)))

theorem holds44_13 : Block.ok 8 data44_13 :=
  Block.pass (b := (Block.add (Block.part data45_9 2521 1531) (Block.part data45_10 0 1801))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_9 2521 1531 (by decide +kernel)) (Block.ok.part holds45_10 0 1801 (by decide +kernel)))

theorem holds44_12 : Block.ok 8 data44_12 :=
  Block.pass (b := (Block.add (Block.part data45_8 3239 813) (Block.part data45_9 0 2521))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_8 3239 813 (by decide +kernel)) (Block.ok.part holds45_9 0 2521 (by decide +kernel)))

theorem holds44_11 : Block.ok 8 data44_11 :=
  Block.pass (b := (Block.part data45_8 34 3205)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds45_8 34 3205 (by decide +kernel))

theorem holds44_10 : Block.ok 8 data44_10 :=
  Block.pass (b := (Block.add (Block.part data45_7 1171 2881) (Block.part data45_8 0 34))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_7 1171 2881 (by decide +kernel)) (Block.ok.part holds45_8 0 34 (by decide +kernel)))

theorem holds44_9 : Block.ok 8 data44_9 :=
  Block.pass (b := (Block.add (Block.part data45_6 2150 1902) (Block.part data45_7 0 1171))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_6 2150 1902 (by decide +kernel)) (Block.ok.part holds45_7 0 1171 (by decide +kernel)))

theorem holds44_8 : Block.ok 8 data44_8 :=
  Block.pass (b := (Block.add (Block.part data45_5 2858 1194) (Block.part data45_6 0 2150))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_5 2858 1194 (by decide +kernel)) (Block.ok.part holds45_6 0 2150 (by decide +kernel)))

theorem holds44_7 : Block.ok 8 data44_7 :=
  Block.pass (b := (Block.part data45_5 13 2845)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds45_5 13 2845 (by decide +kernel))

theorem holds44_6 : Block.ok 8 data44_6 :=
  Block.pass (b := (Block.add (Block.part data45_4 1073 2979) (Block.part data45_5 0 13))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_4 1073 2979 (by decide +kernel)) (Block.ok.part holds45_5 0 13 (by decide +kernel)))

theorem holds44_5 : Block.ok 8 data44_5 :=
  Block.pass (b := (Block.add (Block.part data45_3 1586 2466) (Block.part data45_4 0 1073))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_3 1586 2466 (by decide +kernel)) (Block.ok.part holds45_4 0 1073 (by decide +kernel)))

theorem holds44_4 : Block.ok 8 data44_4 :=
  Block.pass (b := (Block.add (Block.part data45_2 2589 1463) (Block.part data45_3 0 1586))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_2 2589 1463 (by decide +kernel)) (Block.ok.part holds45_3 0 1586 (by decide +kernel)))

theorem holds44_3 : Block.ok 8 data44_3 :=
  Block.pass (b := (Block.add (Block.part data45_1 3707 345) (Block.part data45_2 0 2589))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_1 3707 345 (by decide +kernel)) (Block.ok.part holds45_2 0 2589 (by decide +kernel)))

theorem holds44_2 : Block.ok 8 data44_2 :=
  Block.pass (b := (Block.part data45_1 1043 2664)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds45_1 1043 2664 (by decide +kernel))

theorem holds44_1 : Block.ok 8 data44_1 :=
  Block.pass (b := (Block.add (Block.part data45_0 2636 1415) (Block.part data45_1 0 1043))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_0 2636 1415 (by decide +kernel)) (Block.ok.part holds45_1 0 1043 (by decide +kernel)))

theorem holds44_0 : Block.ok 8 data44_0 :=
  Block.pass (b := (Block.part data45_0 0 2636)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds45_0 0 2636 (by decide +kernel))

theorem holds43_53 : Block.ok 8 data43_53 :=
  Block.pass (b := (Block.part data44_39 1868 2217)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_39 1868 2217 (by decide +kernel))

theorem holds43_52 : Block.ok 8 data43_52 :=
  Block.pass (b := (Block.add (Block.part data44_38 2695 1389) (Block.part data44_39 0 1868))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_38 2695 1389 (by decide +kernel)) (Block.ok.part holds44_39 0 1868 (by decide +kernel)))

theorem holds43_51 : Block.ok 8 data43_51 :=
  Block.pass (b := (Block.add (Block.part data44_37 3492 593) (Block.part data44_38 0 2695))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_37 3492 593 (by decide +kernel)) (Block.ok.part holds44_38 0 2695 (by decide +kernel)))

theorem holds43_50 : Block.ok 8 data43_50 :=
  Block.pass (b := (Block.part data44_37 179 3313)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_37 179 3313 (by decide +kernel))

theorem holds43_49 : Block.ok 8 data43_49 :=
  Block.pass (b := (Block.add (Block.part data44_36 1188 2896) (Block.part data44_37 0 179))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_36 1188 2896 (by decide +kernel)) (Block.ok.part holds44_37 0 179 (by decide +kernel)))

theorem holds43_48 : Block.ok 8 data43_48 :=
  Block.pass (b := (Block.add (Block.part data44_35 1836 2248) (Block.part data44_36 0 1188))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_35 1836 2248 (by decide +kernel)) (Block.ok.part holds44_36 0 1188 (by decide +kernel)))

theorem holds43_47 : Block.ok 8 data43_47 :=
  Block.pass (b := (Block.add (Block.part data44_34 2852 1233) (Block.part data44_35 0 1836))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_34 2852 1233 (by decide +kernel)) (Block.ok.part holds44_35 0 1836 (by decide +kernel)))

theorem holds43_46 : Block.ok 8 data43_46 :=
  Block.pass (b := (Block.add (Block.part data44_33 3841 243) (Block.part data44_34 0 2852))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_33 3841 243 (by decide +kernel)) (Block.ok.part holds44_34 0 2852 (by decide +kernel)))

theorem holds43_45 : Block.ok 8 data43_45 :=
  Block.pass (b := (Block.part data44_33 968 2873)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_33 968 2873 (by decide +kernel))
