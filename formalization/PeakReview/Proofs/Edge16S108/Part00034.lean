module

public import PeakReview.Proofs.Edge16S108.Part00027

/-! Terminal root 16. The kernel checks every transition on 166,951 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S108
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.part data23_15 640 3347)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_15 640 3347 (by decide +kernel))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_14 1331 2662) (Block.part data23_15 0 640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 1331 2662 (by decide +kernel)) (Block.ok.part holds23_15 0 640 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_13 2419 1573) (Block.part data23_14 0 1331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 2419 1573 (by decide +kernel)) (Block.ok.part holds23_14 0 1331 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_12 3492 501) (Block.part data23_13 0 2419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 3492 501 (by decide +kernel)) (Block.ok.part holds23_13 0 2419 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.part data23_12 621 2871)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_12 621 2871 (by decide +kernel))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_11 1617 2376) (Block.part data23_12 0 621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 1617 2376 (by decide +kernel)) (Block.ok.part holds23_12 0 621 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_10 2633 1359) (Block.part data23_11 0 1617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 2633 1359 (by decide +kernel)) (Block.ok.part holds23_11 0 1617 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_9 3492 501) (Block.part data23_10 0 2633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 3492 501 (by decide +kernel)) (Block.ok.part holds23_10 0 2633 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.part data23_9 297 3195)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_9 297 3195 (by decide +kernel))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_8 1151 2841) (Block.part data23_9 0 297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 1151 2841 (by decide +kernel)) (Block.ok.part holds23_9 0 297 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_7 1924 2069) (Block.part data23_8 0 1151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 1924 2069 (by decide +kernel)) (Block.ok.part holds23_8 0 1151 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_6 2556 1436) (Block.part data23_7 0 1924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 2556 1436 (by decide +kernel)) (Block.ok.part holds23_7 0 1924 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_5 3307 686) (Block.part data23_6 0 2556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 3307 686 (by decide +kernel)) (Block.ok.part holds23_6 0 2556 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.part data23_5 203 3104)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_5 203 3104 (by decide +kernel))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 1014 2978) (Block.part data23_5 0 203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1014 2978 (by decide +kernel)) (Block.ok.part holds23_5 0 203 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 1740 2253) (Block.part data23_4 0 1014))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 1740 2253 (by decide +kernel)) (Block.ok.part holds23_4 0 1014 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 2309 1683) (Block.part data23_3 0 1740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2309 1683 (by decide +kernel)) (Block.ok.part holds23_3 0 1740 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 2939 1054) (Block.part data23_2 0 2309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2939 1054 (by decide +kernel)) (Block.ok.part holds23_2 0 2309 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3498 494) (Block.part data23_1 0 2939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3498 494 (by decide +kernel)) (Block.ok.part holds23_1 0 2939 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3498)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3498 (by decide +kernel))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.part data22_31 2245 1675)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_31 2245 1675 (by decide +kernel))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.part data22_31 310 1935)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_31 310 1935 (by decide +kernel))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_30 1692 2227) (Block.part data22_31 0 310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 1692 2227 (by decide +kernel)) (Block.ok.part holds22_31 0 310 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_29 3045 874) (Block.part data22_30 0 1692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 3045 874 (by decide +kernel)) (Block.ok.part holds22_30 0 1692 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.part data22_29 431 2614)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_29 431 2614 (by decide +kernel))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_28 1622 2297) (Block.part data22_29 0 431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 1622 2297 (by decide +kernel)) (Block.ok.part holds22_29 0 431 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_27 2938 981) (Block.part data22_28 0 1622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 2938 981 (by decide +kernel)) (Block.ok.part holds22_28 0 1622 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.part data22_27 368 2570)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_27 368 2570 (by decide +kernel))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_26 1551 2368) (Block.part data22_27 0 368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 1551 2368 (by decide +kernel)) (Block.ok.part holds22_27 0 368 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_25 2935 984) (Block.part data22_26 0 1551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 2935 984 (by decide +kernel)) (Block.ok.part holds22_26 0 1551 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.part data22_25 599 2336)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_25 599 2336 (by decide +kernel))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_24 2246 1673) (Block.part data22_25 0 599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 2246 1673 (by decide +kernel)) (Block.ok.part holds22_25 0 599 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.part data22_24 118 2128)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_24 118 2128 (by decide +kernel))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_23 1865 2055) (Block.part data22_24 0 118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 1865 2055 (by decide +kernel)) (Block.ok.part holds22_24 0 118 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_22 3633 286) (Block.part data22_23 0 1865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 3633 286 (by decide +kernel)) (Block.ok.part holds22_23 0 1865 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.part data22_22 1068 2565)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_22 1068 2565 (by decide +kernel))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_21 2019 1900) (Block.part data22_22 0 1068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 2019 1900 (by decide +kernel)) (Block.ok.part holds22_22 0 1068 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_20 3035 884) (Block.part data22_21 0 2019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 3035 884 (by decide +kernel)) (Block.ok.part holds22_21 0 2019 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.part data22_20 123 2912)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_20 123 2912 (by decide +kernel))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_19 984 2935) (Block.part data22_20 0 123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 984 2935 (by decide +kernel)) (Block.ok.part holds22_20 0 123 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_18 1937 1982) (Block.part data22_19 0 984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 1937 1982 (by decide +kernel)) (Block.ok.part holds22_19 0 984 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_17 2871 1048) (Block.part data22_18 0 1937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 2871 1048 (by decide +kernel)) (Block.ok.part holds22_18 0 1937 (by decide +kernel)))
