module

public import PeakReview.Proofs.Edge20S013.Part00041

/-! Terminal root 20. The kernel checks every transition on 168,370 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_42 : Block.ok 20 data16_42 :=
  Block.pass (b := (Block.add (Block.part data17_46 276 3723) (Block.part data17_47 0 619))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_46 276 3723 (by decide +kernel)) (Block.ok.part holds17_47 0 619 (by decide +kernel)))

theorem holds16_41 : Block.ok 20 data16_41 :=
  Block.pass (b := (Block.add (Block.part data17_44 3941 58) (Block.add data17_45 (Block.part data17_46 0 276)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_44 3941 58 (by decide +kernel)) (Block.ok.add holds17_45 (Block.ok.part holds17_46 0 276 (by decide +kernel))))

theorem holds16_40 : Block.ok 20 data16_40 :=
  Block.pass (b := (Block.add (Block.part data17_43 3414 585) (Block.part data17_44 0 3941))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_43 3414 585 (by decide +kernel)) (Block.ok.part holds17_44 0 3941 (by decide +kernel)))

theorem holds16_39 : Block.ok 20 data16_39 :=
  Block.pass (b := (Block.add (Block.part data17_42 2726 1273) (Block.part data17_43 0 3414))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_42 2726 1273 (by decide +kernel)) (Block.ok.part holds17_43 0 3414 (by decide +kernel)))

theorem holds16_38 : Block.ok 20 data16_38 :=
  Block.pass (b := (Block.add (Block.part data17_41 2162 1837) (Block.part data17_42 0 2726))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_41 2162 1837 (by decide +kernel)) (Block.ok.part holds17_42 0 2726 (by decide +kernel)))

theorem holds16_37 : Block.ok 20 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_40 1435 2564) (Block.part data17_41 0 2162))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_40 1435 2564 (by decide +kernel)) (Block.ok.part holds17_41 0 2162 (by decide +kernel)))

theorem holds16_36 : Block.ok 20 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_39 951 3048) (Block.part data17_40 0 1435))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 951 3048 (by decide +kernel)) (Block.ok.part holds17_40 0 1435 (by decide +kernel)))

theorem holds16_35 : Block.ok 20 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_38 450 3549) (Block.part data17_39 0 951))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 450 3549 (by decide +kernel)) (Block.ok.part holds17_39 0 951 (by decide +kernel)))

theorem holds16_34 : Block.ok 20 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_37 3 3996) (Block.part data17_38 0 450))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 3 3996 (by decide +kernel)) (Block.ok.part holds17_38 0 450 (by decide +kernel)))

theorem holds16_33 : Block.ok 20 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_35 3452 547) (Block.add data17_36 (Block.part data17_37 0 3)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 3452 547 (by decide +kernel)) (Block.ok.add holds17_36 (Block.ok.part holds17_37 0 3 (by decide +kernel))))

theorem holds16_32 : Block.ok 20 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_34 2745 1254) (Block.part data17_35 0 3452))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 2745 1254 (by decide +kernel)) (Block.ok.part holds17_35 0 3452 (by decide +kernel)))

theorem holds16_31 : Block.ok 20 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_33 2190 1809) (Block.part data17_34 0 2745))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 2190 1809 (by decide +kernel)) (Block.ok.part holds17_34 0 2745 (by decide +kernel)))

theorem holds16_30 : Block.ok 20 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_32 1793 2206) (Block.part data17_33 0 2190))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 1793 2206 (by decide +kernel)) (Block.ok.part holds17_33 0 2190 (by decide +kernel)))

theorem holds16_29 : Block.ok 20 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_31 1443 2556) (Block.part data17_32 0 1793))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 1443 2556 (by decide +kernel)) (Block.ok.part holds17_32 0 1793 (by decide +kernel)))

theorem holds16_28 : Block.ok 20 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_30 1069 2930) (Block.part data17_31 0 1443))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 1069 2930 (by decide +kernel)) (Block.ok.part holds17_31 0 1443 (by decide +kernel)))

theorem holds16_27 : Block.ok 20 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_29 545 3454) (Block.part data17_30 0 1069))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 545 3454 (by decide +kernel)) (Block.ok.part holds17_30 0 1069 (by decide +kernel)))

theorem holds16_26 : Block.ok 20 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_28 169 3830) (Block.part data17_29 0 545))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 169 3830 (by decide +kernel)) (Block.ok.part holds17_29 0 545 (by decide +kernel)))

theorem holds16_25 : Block.ok 20 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_26 3738 261) (Block.add data17_27 (Block.part data17_28 0 169)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 3738 261 (by decide +kernel)) (Block.ok.add holds17_27 (Block.ok.part holds17_28 0 169 (by decide +kernel))))

theorem holds16_24 : Block.ok 20 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_25 3323 676) (Block.part data17_26 0 3738))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 3323 676 (by decide +kernel)) (Block.ok.part holds17_26 0 3738 (by decide +kernel)))

theorem holds16_23 : Block.ok 20 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_24 2997 1002) (Block.part data17_25 0 3323))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 2997 1002 (by decide +kernel)) (Block.ok.part holds17_25 0 3323 (by decide +kernel)))

theorem holds16_22 : Block.ok 20 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_23 2679 1320) (Block.part data17_24 0 2997))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 2679 1320 (by decide +kernel)) (Block.ok.part holds17_24 0 2997 (by decide +kernel)))

theorem holds16_21 : Block.ok 20 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_22 2228 1771) (Block.part data17_23 0 2679))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 2228 1771 (by decide +kernel)) (Block.ok.part holds17_23 0 2679 (by decide +kernel)))

theorem holds16_20 : Block.ok 20 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_21 1731 2268) (Block.part data17_22 0 2228))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 1731 2268 (by decide +kernel)) (Block.ok.part holds17_22 0 2228 (by decide +kernel)))

theorem holds16_19 : Block.ok 20 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_20 1333 2666) (Block.part data17_21 0 1731))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 1333 2666 (by decide +kernel)) (Block.ok.part holds17_21 0 1731 (by decide +kernel)))

theorem holds16_18 : Block.ok 20 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_19 837 3162) (Block.part data17_20 0 1333))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 837 3162 (by decide +kernel)) (Block.ok.part holds17_20 0 1333 (by decide +kernel)))

theorem holds16_17 : Block.ok 20 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_18 424 3575) (Block.part data17_19 0 837))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 424 3575 (by decide +kernel)) (Block.ok.part holds17_19 0 837 (by decide +kernel)))

theorem holds16_16 : Block.ok 20 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_16 3809 190) (Block.add data17_17 (Block.part data17_18 0 424)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 3809 190 (by decide +kernel)) (Block.ok.add holds17_17 (Block.ok.part holds17_18 0 424 (by decide +kernel))))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_15 3264 735) (Block.part data17_16 0 3809))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 3264 735 (by decide +kernel)) (Block.ok.part holds17_16 0 3809 (by decide +kernel)))

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_14 2655 1344) (Block.part data17_15 0 3264))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 2655 1344 (by decide +kernel)) (Block.ok.part holds17_15 0 3264 (by decide +kernel)))

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_13 1983 2016) (Block.part data17_14 0 2655))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 1983 2016 (by decide +kernel)) (Block.ok.part holds17_14 0 2655 (by decide +kernel)))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_12 1457 2542) (Block.part data17_13 0 1983))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 1457 2542 (by decide +kernel)) (Block.ok.part holds17_13 0 1983 (by decide +kernel)))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_11 984 3015) (Block.part data17_12 0 1457))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 984 3015 (by decide +kernel)) (Block.ok.part holds17_12 0 1457 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_10 622 3377) (Block.part data17_11 0 984))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 622 3377 (by decide +kernel)) (Block.ok.part holds17_11 0 984 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_9 356 3643) (Block.part data17_10 0 622))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 356 3643 (by decide +kernel)) (Block.ok.part holds17_10 0 622 (by decide +kernel)))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_8 309 3690) (Block.part data17_9 0 356))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 309 3690 (by decide +kernel)) (Block.ok.part holds17_9 0 356 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 127 3872) (Block.part data17_8 0 309))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 127 3872 (by decide +kernel)) (Block.ok.part holds17_8 0 309 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 56 3943) (Block.part data17_7 0 127))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 56 3943 (by decide +kernel)) (Block.ok.part holds17_7 0 127 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_4 3916 83) (Block.add data17_5 (Block.part data17_6 0 56)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 3916 83 (by decide +kernel)) (Block.ok.add holds17_5 (Block.ok.part holds17_6 0 56 (by decide +kernel))))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_3 3912 87) (Block.part data17_4 0 3916))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3912 87 (by decide +kernel)) (Block.ok.part holds17_4 0 3916 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_2 3938 61) (Block.part data17_3 0 3912))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 3938 61 (by decide +kernel)) (Block.ok.part holds17_3 0 3912 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 3985 14) (Block.part data17_2 0 3938))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 3985 14 (by decide +kernel)) (Block.ok.part holds17_2 0 3938 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3901 98) (Block.part data17_1 0 3985))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3901 98 (by decide +kernel)) (Block.ok.part holds17_1 0 3985 (by decide +kernel)))
