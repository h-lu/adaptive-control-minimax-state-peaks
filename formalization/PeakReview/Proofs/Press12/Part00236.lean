module

public import PeakReview.Proofs.Press12.Part00229

/-! Terminal root 12. The kernel checks every transition on 167,230 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds27_26 : Block.ok 12 data27_26 :=
  Block.pass (b := (Block.add (Block.part data28_33 3181 896) (Block.add data28_34 (Block.part data28_35 0 70)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_33 3181 896 (by decide +kernel)) (Block.ok.add holds28_34 (Block.ok.part holds28_35 0 70 (by decide +kernel))))

theorem holds27_25 : Block.ok 12 data27_25 :=
  Block.pass (b := (Block.add (Block.part data28_32 1976 2101) (Block.part data28_33 0 3181))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_32 1976 2101 (by decide +kernel)) (Block.ok.part holds28_33 0 3181 (by decide +kernel)))

theorem holds27_24 : Block.ok 12 data27_24 :=
  Block.pass (b := (Block.add (Block.part data28_31 807 3270) (Block.part data28_32 0 1976))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_31 807 3270 (by decide +kernel)) (Block.ok.part holds28_32 0 1976 (by decide +kernel)))

theorem holds27_23 : Block.ok 12 data27_23 :=
  Block.pass (b := (Block.add (Block.part data28_29 3713 364) (Block.add data28_30 (Block.part data28_31 0 807)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_29 3713 364 (by decide +kernel)) (Block.ok.add holds28_30 (Block.ok.part holds28_31 0 807 (by decide +kernel))))

theorem holds27_22 : Block.ok 12 data27_22 :=
  Block.pass (b := (Block.add (Block.part data28_28 2487 1590) (Block.part data28_29 0 3713))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_28 2487 1590 (by decide +kernel)) (Block.ok.part holds28_29 0 3713 (by decide +kernel)))

theorem holds27_21 : Block.ok 12 data27_21 :=
  Block.pass (b := (Block.add (Block.part data28_27 1386 2691) (Block.part data28_28 0 2487))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_27 1386 2691 (by decide +kernel)) (Block.ok.part holds28_28 0 2487 (by decide +kernel)))

theorem holds27_20 : Block.ok 12 data27_20 :=
  Block.pass (b := (Block.add (Block.part data28_26 206 3871) (Block.part data28_27 0 1386))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_26 206 3871 (by decide +kernel)) (Block.ok.part holds28_27 0 1386 (by decide +kernel)))

theorem holds27_19 : Block.ok 12 data27_19 :=
  Block.pass (b := (Block.add (Block.part data28_24 3153 924) (Block.add data28_25 (Block.part data28_26 0 206)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_24 3153 924 (by decide +kernel)) (Block.ok.add holds28_25 (Block.ok.part holds28_26 0 206 (by decide +kernel))))

theorem holds27_18 : Block.ok 12 data27_18 :=
  Block.pass (b := (Block.add (Block.part data28_23 1927 2150) (Block.part data28_24 0 3153))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_23 1927 2150 (by decide +kernel)) (Block.ok.part holds28_24 0 3153 (by decide +kernel)))

theorem holds27_17 : Block.ok 12 data27_17 :=
  Block.pass (b := (Block.add (Block.part data28_22 711 3366) (Block.part data28_23 0 1927))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_22 711 3366 (by decide +kernel)) (Block.ok.part holds28_23 0 1927 (by decide +kernel)))

theorem holds27_16 : Block.ok 12 data27_16 :=
  Block.pass (b := (Block.add (Block.part data28_20 3521 556) (Block.add data28_21 (Block.part data28_22 0 711)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_20 3521 556 (by decide +kernel)) (Block.ok.add holds28_21 (Block.ok.part holds28_22 0 711 (by decide +kernel))))

theorem holds27_15 : Block.ok 12 data27_15 :=
  Block.pass (b := (Block.add (Block.part data28_19 2301 1777) (Block.part data28_20 0 3521))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_19 2301 1777 (by decide +kernel)) (Block.ok.part holds28_20 0 3521 (by decide +kernel)))

theorem holds27_14 : Block.ok 12 data27_14 :=
  Block.pass (b := (Block.add (Block.part data28_18 1073 3004) (Block.part data28_19 0 2301))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_18 1073 3004 (by decide +kernel)) (Block.ok.part holds28_19 0 2301 (by decide +kernel)))

theorem holds27_13 : Block.ok 12 data27_13 :=
  Block.pass (b := (Block.add (Block.part data28_16 3993 84) (Block.add data28_17 (Block.part data28_18 0 1073)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_16 3993 84 (by decide +kernel)) (Block.ok.add holds28_17 (Block.ok.part holds28_18 0 1073 (by decide +kernel))))

theorem holds27_12 : Block.ok 12 data27_12 :=
  Block.pass (b := (Block.add (Block.part data28_15 2808 1269) (Block.part data28_16 0 3993))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_15 2808 1269 (by decide +kernel)) (Block.ok.part holds28_16 0 3993 (by decide +kernel)))

theorem holds27_11 : Block.ok 12 data27_11 :=
  Block.pass (b := (Block.add (Block.part data28_14 1751 2326) (Block.part data28_15 0 2808))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_14 1751 2326 (by decide +kernel)) (Block.ok.part holds28_15 0 2808 (by decide +kernel)))

theorem holds27_10 : Block.ok 12 data27_10 :=
  Block.pass (b := (Block.add (Block.part data28_13 615 3462) (Block.part data28_14 0 1751))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_13 615 3462 (by decide +kernel)) (Block.ok.part holds28_14 0 1751 (by decide +kernel)))

theorem holds27_9 : Block.ok 12 data27_9 :=
  Block.pass (b := (Block.add (Block.part data28_11 3391 686) (Block.add data28_12 (Block.part data28_13 0 615)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_11 3391 686 (by decide +kernel)) (Block.ok.add holds28_12 (Block.ok.part holds28_13 0 615 (by decide +kernel))))

theorem holds27_8 : Block.ok 12 data27_8 :=
  Block.pass (b := (Block.add (Block.part data28_10 2157 1920) (Block.part data28_11 0 3391))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_10 2157 1920 (by decide +kernel)) (Block.ok.part holds28_11 0 3391 (by decide +kernel)))

theorem holds27_7 : Block.ok 12 data27_7 :=
  Block.pass (b := (Block.add (Block.part data28_9 883 3194) (Block.part data28_10 0 2157))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_9 883 3194 (by decide +kernel)) (Block.ok.part holds28_10 0 2157 (by decide +kernel)))

theorem holds27_6 : Block.ok 12 data27_6 :=
  Block.pass (b := (Block.add (Block.part data28_7 3659 418) (Block.add data28_8 (Block.part data28_9 0 883)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_7 3659 418 (by decide +kernel)) (Block.ok.add holds28_8 (Block.ok.part holds28_9 0 883 (by decide +kernel))))

theorem holds27_5 : Block.ok 12 data27_5 :=
  Block.pass (b := (Block.add (Block.part data28_6 2529 1548) (Block.part data28_7 0 3659))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_6 2529 1548 (by decide +kernel)) (Block.ok.part holds28_7 0 3659 (by decide +kernel)))

theorem holds27_4 : Block.ok 12 data27_4 :=
  Block.pass (b := (Block.add (Block.part data28_5 1330 2747) (Block.part data28_6 0 2529))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_5 1330 2747 (by decide +kernel)) (Block.ok.part holds28_6 0 2529 (by decide +kernel)))

theorem holds27_3 : Block.ok 12 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_4 69 4008) (Block.part data28_5 0 1330))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_4 69 4008 (by decide +kernel)) (Block.ok.part holds28_5 0 1330 (by decide +kernel)))

theorem holds27_2 : Block.ok 12 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_2 2851 1226) (Block.add data28_3 (Block.part data28_4 0 69)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 2851 1226 (by decide +kernel)) (Block.ok.add holds28_3 (Block.ok.part holds28_4 0 69 (by decide +kernel))))

theorem holds27_1 : Block.ok 12 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_1 1441 2636) (Block.part data28_2 0 2851))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 1441 2636 (by decide +kernel)) (Block.ok.part holds28_2 0 2851 (by decide +kernel)))

theorem holds27_0 : Block.ok 12 data27_0 :=
  Block.pass (b := (Block.add data28_0 (Block.part data28_1 0 1441))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add holds28_0 (Block.ok.part holds28_1 0 1441 (by decide +kernel)))

theorem holds26_21 : Block.ok 12 data26_21 :=
  Block.pass (b := (Block.add (Block.part data27_29 2605 1368) data27_30)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_29 2605 1368 (by decide +kernel)) holds27_30)

theorem holds26_20 : Block.ok 12 data26_20 :=
  Block.pass (b := (Block.add (Block.part data27_28 1157 2816) (Block.part data27_29 0 2605))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_28 1157 2816 (by decide +kernel)) (Block.ok.part holds27_29 0 2605 (by decide +kernel)))

theorem holds26_19 : Block.ok 12 data26_19 :=
  Block.pass (b := (Block.add (Block.part data27_26 3669 304) (Block.add data27_27 (Block.part data27_28 0 1157)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_26 3669 304 (by decide +kernel)) (Block.ok.add holds27_27 (Block.ok.part holds27_28 0 1157 (by decide +kernel))))

theorem holds26_18 : Block.ok 12 data26_18 :=
  Block.pass (b := (Block.add (Block.part data27_25 2221 1752) (Block.part data27_26 0 3669))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_25 2221 1752 (by decide +kernel)) (Block.ok.part holds27_26 0 3669 (by decide +kernel)))

theorem holds26_17 : Block.ok 12 data26_17 :=
  Block.pass (b := (Block.add (Block.part data27_24 503 3471) (Block.part data27_25 0 2221))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_24 503 3471 (by decide +kernel)) (Block.ok.part holds27_25 0 2221 (by decide +kernel)))

theorem holds26_16 : Block.ok 12 data26_16 :=
  Block.pass (b := (Block.add (Block.part data27_22 2848 1125) (Block.add data27_23 (Block.part data27_24 0 503)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_22 2848 1125 (by decide +kernel)) (Block.ok.add holds27_23 (Block.ok.part holds27_24 0 503 (by decide +kernel))))

theorem holds26_15 : Block.ok 12 data26_15 :=
  Block.pass (b := (Block.add (Block.part data27_21 1295 2679) (Block.part data27_22 0 2848))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_21 1295 2679 (by decide +kernel)) (Block.ok.part holds27_22 0 2848 (by decide +kernel)))

theorem holds26_14 : Block.ok 12 data26_14 :=
  Block.pass (b := (Block.add (Block.part data27_19 3754 219) (Block.add data27_20 (Block.part data27_21 0 1295)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_19 3754 219 (by decide +kernel)) (Block.ok.add holds27_20 (Block.ok.part holds27_21 0 1295 (by decide +kernel))))

theorem holds26_13 : Block.ok 12 data26_13 :=
  Block.pass (b := (Block.add (Block.part data27_18 2152 1822) (Block.part data27_19 0 3754))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_18 2152 1822 (by decide +kernel)) (Block.ok.part holds27_19 0 3754 (by decide +kernel)))

theorem holds26_12 : Block.ok 12 data26_12 :=
  Block.pass (b := (Block.add (Block.part data27_17 506 3467) (Block.part data27_18 0 2152))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_17 506 3467 (by decide +kernel)) (Block.ok.part holds27_18 0 2152 (by decide +kernel)))

theorem holds26_11 : Block.ok 12 data26_11 :=
  Block.pass (b := (Block.add (Block.part data27_15 2824 1150) (Block.add data27_16 (Block.part data27_17 0 506)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_15 2824 1150 (by decide +kernel)) (Block.ok.add holds27_16 (Block.ok.part holds27_17 0 506 (by decide +kernel))))

theorem holds26_10 : Block.ok 12 data26_10 :=
  Block.pass (b := (Block.add (Block.part data27_14 1230 2743) (Block.part data27_15 0 2824))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_14 1230 2743 (by decide +kernel)) (Block.ok.part holds27_15 0 2824 (by decide +kernel)))

theorem holds26_9 : Block.ok 12 data26_9 :=
  Block.pass (b := (Block.add (Block.part data27_12 3622 352) (Block.add data27_13 (Block.part data27_14 0 1230)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_12 3622 352 (by decide +kernel)) (Block.ok.add holds27_13 (Block.ok.part holds27_14 0 1230 (by decide +kernel))))

theorem holds26_8 : Block.ok 12 data26_8 :=
  Block.pass (b := (Block.add (Block.part data27_11 1993 1980) (Block.part data27_12 0 3622))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_11 1993 1980 (by decide +kernel)) (Block.ok.part holds27_12 0 3622 (by decide +kernel)))

theorem holds26_7 : Block.ok 12 data26_7 :=
  Block.pass (b := (Block.add (Block.part data27_10 330 3643) (Block.part data27_11 0 1993))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_10 330 3643 (by decide +kernel)) (Block.ok.part holds27_11 0 1993 (by decide +kernel)))
