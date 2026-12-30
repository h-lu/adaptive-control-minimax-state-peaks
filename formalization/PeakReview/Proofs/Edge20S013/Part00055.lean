module

public import PeakReview.Proofs.Edge20S013.Part00048

/-! Terminal root 20. The kernel checks every transition on 166,308 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3901)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3901 (by decide +kernel))

theorem holds15_45 : Block.ok 20 data15_45 :=
  Block.pass (b := (Block.add (Block.part data16_51 3316 693) data16_52)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_51 3316 693 (by decide +kernel)) holds16_52)

theorem holds15_44 : Block.ok 20 data15_44 :=
  Block.pass (b := (Block.add (Block.part data16_50 2815 1194) (Block.part data16_51 0 3316))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_50 2815 1194 (by decide +kernel)) (Block.ok.part holds16_51 0 3316 (by decide +kernel)))

theorem holds15_43 : Block.ok 20 data15_43 :=
  Block.pass (b := (Block.add (Block.part data16_49 2308 1701) (Block.part data16_50 0 2815))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_49 2308 1701 (by decide +kernel)) (Block.ok.part holds16_50 0 2815 (by decide +kernel)))

theorem holds15_42 : Block.ok 20 data15_42 :=
  Block.pass (b := (Block.add (Block.part data16_48 1888 2121) (Block.part data16_49 0 2308))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_48 1888 2121 (by decide +kernel)) (Block.ok.part holds16_49 0 2308 (by decide +kernel)))

theorem holds15_41 : Block.ok 20 data15_41 :=
  Block.pass (b := (Block.add (Block.part data16_47 1380 2628) (Block.part data16_48 0 1888))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_47 1380 2628 (by decide +kernel)) (Block.ok.part holds16_48 0 1888 (by decide +kernel)))

theorem holds15_40 : Block.ok 20 data15_40 :=
  Block.pass (b := (Block.add (Block.part data16_46 929 3080) (Block.part data16_47 0 1380))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_46 929 3080 (by decide +kernel)) (Block.ok.part holds16_47 0 1380 (by decide +kernel)))

theorem holds15_39 : Block.ok 20 data15_39 :=
  Block.pass (b := (Block.add (Block.part data16_45 356 3653) (Block.part data16_46 0 929))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_45 356 3653 (by decide +kernel)) (Block.ok.part holds16_46 0 929 (by decide +kernel)))

theorem holds15_38 : Block.ok 20 data15_38 :=
  Block.pass (b := (Block.add (Block.part data16_43 3704 305) (Block.add data16_44 (Block.part data16_45 0 356)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_43 3704 305 (by decide +kernel)) (Block.ok.add holds16_44 (Block.ok.part holds16_45 0 356 (by decide +kernel))))

theorem holds15_37 : Block.ok 20 data15_37 :=
  Block.pass (b := (Block.add (Block.part data16_42 3164 844) (Block.part data16_43 0 3704))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_42 3164 844 (by decide +kernel)) (Block.ok.part holds16_43 0 3704 (by decide +kernel)))

theorem holds15_36 : Block.ok 20 data15_36 :=
  Block.pass (b := (Block.add (Block.part data16_41 2591 1418) (Block.part data16_42 0 3164))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_41 2591 1418 (by decide +kernel)) (Block.ok.part holds16_42 0 3164 (by decide +kernel)))

theorem holds15_35 : Block.ok 20 data15_35 :=
  Block.pass (b := (Block.add (Block.part data16_40 1991 2018) (Block.part data16_41 0 2591))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_40 1991 2018 (by decide +kernel)) (Block.ok.part holds16_41 0 2591 (by decide +kernel)))

theorem holds15_34 : Block.ok 20 data15_34 :=
  Block.pass (b := (Block.add (Block.part data16_39 1333 2676) (Block.part data16_40 0 1991))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_39 1333 2676 (by decide +kernel)) (Block.ok.part holds16_40 0 1991 (by decide +kernel)))

theorem holds15_33 : Block.ok 20 data15_33 :=
  Block.pass (b := (Block.add (Block.part data16_38 629 3380) (Block.part data16_39 0 1333))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_38 629 3380 (by decide +kernel)) (Block.ok.part holds16_39 0 1333 (by decide +kernel)))

theorem holds15_32 : Block.ok 20 data15_32 :=
  Block.pass (b := (Block.add (Block.part data16_36 3950 59) (Block.add data16_37 (Block.part data16_38 0 629)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_36 3950 59 (by decide +kernel)) (Block.ok.add holds16_37 (Block.ok.part holds16_38 0 629 (by decide +kernel))))

theorem holds15_31 : Block.ok 20 data15_31 :=
  Block.pass (b := (Block.add (Block.part data16_35 3295 714) (Block.part data16_36 0 3950))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_35 3295 714 (by decide +kernel)) (Block.ok.part holds16_36 0 3950 (by decide +kernel)))

theorem holds15_30 : Block.ok 20 data15_30 :=
  Block.pass (b := (Block.add (Block.part data16_34 2556 1453) (Block.part data16_35 0 3295))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_34 2556 1453 (by decide +kernel)) (Block.ok.part holds16_35 0 3295 (by decide +kernel)))

theorem holds15_29 : Block.ok 20 data15_29 :=
  Block.pass (b := (Block.add (Block.part data16_33 1790 2219) (Block.part data16_34 0 2556))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_33 1790 2219 (by decide +kernel)) (Block.ok.part holds16_34 0 2556 (by decide +kernel)))

theorem holds15_28 : Block.ok 20 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_32 1143 2866) (Block.part data16_33 0 1790))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_32 1143 2866 (by decide +kernel)) (Block.ok.part holds16_33 0 1790 (by decide +kernel)))

theorem holds15_27 : Block.ok 20 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_31 448 3560) (Block.part data16_32 0 1143))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_31 448 3560 (by decide +kernel)) (Block.ok.part holds16_32 0 1143 (by decide +kernel)))

theorem holds15_26 : Block.ok 20 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_29 3824 185) (Block.add data16_30 (Block.part data16_31 0 448)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 3824 185 (by decide +kernel)) (Block.ok.add holds16_30 (Block.ok.part holds16_31 0 448 (by decide +kernel))))

theorem holds15_25 : Block.ok 20 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_28 3167 842) (Block.part data16_29 0 3824))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 3167 842 (by decide +kernel)) (Block.ok.part holds16_29 0 3824 (by decide +kernel)))

theorem holds15_24 : Block.ok 20 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_27 2569 1440) (Block.part data16_28 0 3167))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 2569 1440 (by decide +kernel)) (Block.ok.part holds16_28 0 3167 (by decide +kernel)))

theorem holds15_23 : Block.ok 20 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_26 1947 2061) (Block.part data16_27 0 2569))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 1947 2061 (by decide +kernel)) (Block.ok.part holds16_27 0 2569 (by decide +kernel)))

theorem holds15_22 : Block.ok 20 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_25 1258 2751) (Block.part data16_26 0 1947))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 1258 2751 (by decide +kernel)) (Block.ok.part holds16_26 0 1947 (by decide +kernel)))

theorem holds15_21 : Block.ok 20 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_24 629 3380) (Block.part data16_25 0 1258))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 629 3380 (by decide +kernel)) (Block.ok.part holds16_25 0 1258 (by decide +kernel)))

theorem holds15_20 : Block.ok 20 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_23 39 3970) (Block.part data16_24 0 629))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 39 3970 (by decide +kernel)) (Block.ok.part holds16_24 0 629 (by decide +kernel)))

theorem holds15_19 : Block.ok 20 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_21 3374 634) (Block.add data16_22 (Block.part data16_23 0 39)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 3374 634 (by decide +kernel)) (Block.ok.add holds16_22 (Block.ok.part holds16_23 0 39 (by decide +kernel))))

theorem holds15_18 : Block.ok 20 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_20 2712 1297) (Block.part data16_21 0 3374))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 2712 1297 (by decide +kernel)) (Block.ok.part holds16_21 0 3374 (by decide +kernel)))

theorem holds15_17 : Block.ok 20 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_19 1944 2065) (Block.part data16_20 0 2712))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 1944 2065 (by decide +kernel)) (Block.ok.part holds16_20 0 2712 (by decide +kernel)))

theorem holds15_16 : Block.ok 20 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_18 1187 2822) (Block.part data16_19 0 1944))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 1187 2822 (by decide +kernel)) (Block.ok.part holds16_19 0 1944 (by decide +kernel)))

theorem holds15_15 : Block.ok 20 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_17 549 3460) (Block.part data16_18 0 1187))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 549 3460 (by decide +kernel)) (Block.ok.part holds16_18 0 1187 (by decide +kernel)))

theorem holds15_14 : Block.ok 20 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_15 3939 69) (Block.add data16_16 (Block.part data16_17 0 549)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3939 69 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 549 (by decide +kernel))))

theorem holds15_13 : Block.ok 20 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_14 3217 792) (Block.part data16_15 0 3939))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 3217 792 (by decide +kernel)) (Block.ok.part holds16_15 0 3939 (by decide +kernel)))

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_13 2514 1495) (Block.part data16_14 0 3217))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 2514 1495 (by decide +kernel)) (Block.ok.part holds16_14 0 3217 (by decide +kernel)))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_12 1774 2235) (Block.part data16_13 0 2514))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 1774 2235 (by decide +kernel)) (Block.ok.part holds16_13 0 2514 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_11 1037 2972) (Block.part data16_12 0 1774))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1037 2972 (by decide +kernel)) (Block.ok.part holds16_12 0 1774 (by decide +kernel)))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_10 279 3729) (Block.part data16_11 0 1037))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 279 3729 (by decide +kernel)) (Block.ok.part holds16_11 0 1037 (by decide +kernel)))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_8 3614 395) (Block.add data16_9 (Block.part data16_10 0 279)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 3614 395 (by decide +kernel)) (Block.ok.add holds16_9 (Block.ok.part holds16_10 0 279 (by decide +kernel))))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_7 3052 957) (Block.part data16_8 0 3614))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 3052 957 (by decide +kernel)) (Block.ok.part holds16_8 0 3614 (by decide +kernel)))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_6 2474 1535) (Block.part data16_7 0 3052))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2474 1535 (by decide +kernel)) (Block.ok.part holds16_7 0 3052 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 1885 2123) (Block.part data16_6 0 2474))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 1885 2123 (by decide +kernel)) (Block.ok.part holds16_6 0 2474 (by decide +kernel)))
