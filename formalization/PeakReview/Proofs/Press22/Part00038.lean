module

public import PeakReview.Proofs.Press22.Part00032

/-! Terminal root 22. The kernel checks every transition on 146,144 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds34_50 : Block.ok 22 data34_50 :=
  Block.pass (b := (Block.add (Block.part data35_45 2898 1188) (Block.part data35_46 0 2272))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_45 2898 1188 (by decide +kernel)) (Block.ok.part holds35_46 0 2272 (by decide +kernel)))

theorem holds34_49 : Block.ok 22 data34_49 :=
  Block.pass (b := (Block.add (Block.part data35_44 4029 57) (Block.part data35_45 0 2898))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_44 4029 57 (by decide +kernel)) (Block.ok.part holds35_45 0 2898 (by decide +kernel)))

theorem holds34_48 : Block.ok 22 data34_48 :=
  Block.pass (b := (Block.part data35_44 973 3056)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_44 973 3056 (by decide +kernel))

theorem holds34_47 : Block.ok 22 data34_47 :=
  Block.pass (b := (Block.add (Block.part data35_43 1831 2256) (Block.part data35_44 0 973))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_43 1831 2256 (by decide +kernel)) (Block.ok.part holds35_44 0 973 (by decide +kernel)))

theorem holds34_46 : Block.ok 22 data34_46 :=
  Block.pass (b := (Block.add (Block.part data35_42 2692 1394) (Block.part data35_43 0 1831))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_42 2692 1394 (by decide +kernel)) (Block.ok.part holds35_43 0 1831 (by decide +kernel)))

theorem holds34_45 : Block.ok 22 data34_45 :=
  Block.pass (b := (Block.add (Block.part data35_41 3360 726) (Block.part data35_42 0 2692))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_41 3360 726 (by decide +kernel)) (Block.ok.part holds35_42 0 2692 (by decide +kernel)))

theorem holds34_44 : Block.ok 22 data34_44 :=
  Block.pass (b := (Block.part data35_41 130 3230)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_41 130 3230 (by decide +kernel))

theorem holds34_43 : Block.ok 22 data34_43 :=
  Block.pass (b := (Block.add (Block.part data35_40 941 3145) (Block.part data35_41 0 130))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_40 941 3145 (by decide +kernel)) (Block.ok.part holds35_41 0 130 (by decide +kernel)))

theorem holds34_42 : Block.ok 22 data34_42 :=
  Block.pass (b := (Block.add (Block.part data35_39 1811 2275) (Block.part data35_40 0 941))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_39 1811 2275 (by decide +kernel)) (Block.ok.part holds35_40 0 941 (by decide +kernel)))

theorem holds34_41 : Block.ok 22 data34_41 :=
  Block.pass (b := (Block.add (Block.part data35_38 2563 1524) (Block.part data35_39 0 1811))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_38 2563 1524 (by decide +kernel)) (Block.ok.part holds35_39 0 1811 (by decide +kernel)))

theorem holds34_40 : Block.ok 22 data34_40 :=
  Block.pass (b := (Block.add (Block.part data35_37 3484 602) (Block.part data35_38 0 2563))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_37 3484 602 (by decide +kernel)) (Block.ok.part holds35_38 0 2563 (by decide +kernel)))

theorem holds34_39 : Block.ok 22 data34_39 :=
  Block.pass (b := (Block.part data35_37 315 3169)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_37 315 3169 (by decide +kernel))

theorem holds34_38 : Block.ok 22 data34_38 :=
  Block.pass (b := (Block.add (Block.part data35_36 987 3099) (Block.part data35_37 0 315))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_36 987 3099 (by decide +kernel)) (Block.ok.part holds35_37 0 315 (by decide +kernel)))

theorem holds34_37 : Block.ok 22 data34_37 :=
  Block.pass (b := (Block.add (Block.part data35_35 1252 2834) (Block.part data35_36 0 987))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_35 1252 2834 (by decide +kernel)) (Block.ok.part holds35_36 0 987 (by decide +kernel)))

theorem holds34_36 : Block.ok 22 data34_36 :=
  Block.pass (b := (Block.add (Block.part data35_34 1325 2761) (Block.part data35_35 0 1252))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_34 1325 2761 (by decide +kernel)) (Block.ok.part holds35_35 0 1252 (by decide +kernel)))

theorem holds34_35 : Block.ok 22 data34_35 :=
  Block.pass (b := (Block.add (Block.part data35_33 1365 2722) (Block.part data35_34 0 1325))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_33 1365 2722 (by decide +kernel)) (Block.ok.part holds35_34 0 1325 (by decide +kernel)))

theorem holds34_34 : Block.ok 22 data34_34 :=
  Block.pass (b := (Block.add (Block.part data35_32 1419 2667) (Block.part data35_33 0 1365))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_32 1419 2667 (by decide +kernel)) (Block.ok.part holds35_33 0 1365 (by decide +kernel)))

theorem holds34_33 : Block.ok 22 data34_33 :=
  Block.pass (b := (Block.add (Block.part data35_31 1540 2546) (Block.part data35_32 0 1419))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_31 1540 2546 (by decide +kernel)) (Block.ok.part holds35_32 0 1419 (by decide +kernel)))

theorem holds34_32 : Block.ok 22 data34_32 :=
  Block.pass (b := (Block.add (Block.part data35_30 1763 2323) (Block.part data35_31 0 1540))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_30 1763 2323 (by decide +kernel)) (Block.ok.part holds35_31 0 1540 (by decide +kernel)))

theorem holds34_31 : Block.ok 22 data34_31 :=
  Block.pass (b := (Block.add (Block.part data35_29 2063 2023) (Block.part data35_30 0 1763))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_29 2063 2023 (by decide +kernel)) (Block.ok.part holds35_30 0 1763 (by decide +kernel)))

theorem holds34_30 : Block.ok 22 data34_30 :=
  Block.pass (b := (Block.add (Block.part data35_28 2344 1743) (Block.part data35_29 0 2063))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_28 2344 1743 (by decide +kernel)) (Block.ok.part holds35_29 0 2063 (by decide +kernel)))

theorem holds34_29 : Block.ok 22 data34_29 :=
  Block.pass (b := (Block.add (Block.part data35_27 2520 1566) (Block.part data35_28 0 2344))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_27 2520 1566 (by decide +kernel)) (Block.ok.part holds35_28 0 2344 (by decide +kernel)))

theorem holds34_28 : Block.ok 22 data34_28 :=
  Block.pass (b := (Block.add (Block.part data35_26 2621 1465) (Block.part data35_27 0 2520))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_26 2621 1465 (by decide +kernel)) (Block.ok.part holds35_27 0 2520 (by decide +kernel)))

theorem holds34_27 : Block.ok 22 data34_27 :=
  Block.pass (b := (Block.add (Block.part data35_25 2592 1494) (Block.part data35_26 0 2621))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_25 2592 1494 (by decide +kernel)) (Block.ok.part holds35_26 0 2621 (by decide +kernel)))

theorem holds34_26 : Block.ok 22 data34_26 :=
  Block.pass (b := (Block.add (Block.part data35_24 2700 1387) (Block.part data35_25 0 2592))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_24 2700 1387 (by decide +kernel)) (Block.ok.part holds35_25 0 2592 (by decide +kernel)))

theorem holds34_25 : Block.ok 22 data34_25 :=
  Block.pass (b := (Block.add (Block.part data35_23 2874 1212) (Block.part data35_24 0 2700))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_23 2874 1212 (by decide +kernel)) (Block.ok.part holds35_24 0 2700 (by decide +kernel)))

theorem holds34_24 : Block.ok 22 data34_24 :=
  Block.pass (b := (Block.add (Block.part data35_22 3167 919) (Block.part data35_23 0 2874))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_22 3167 919 (by decide +kernel)) (Block.ok.part holds35_23 0 2874 (by decide +kernel)))

theorem holds34_23 : Block.ok 22 data34_23 :=
  Block.pass (b := (Block.add (Block.part data35_21 3374 712) (Block.part data35_22 0 3167))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_21 3374 712 (by decide +kernel)) (Block.ok.part holds35_22 0 3167 (by decide +kernel)))

theorem holds34_22 : Block.ok 22 data34_22 :=
  Block.pass (b := (Block.add (Block.part data35_20 3379 707) (Block.part data35_21 0 3374))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_20 3379 707 (by decide +kernel)) (Block.ok.part holds35_21 0 3374 (by decide +kernel)))

theorem holds34_21 : Block.ok 22 data34_21 :=
  Block.pass (b := (Block.add (Block.part data35_19 3465 622) (Block.part data35_20 0 3379))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_19 3465 622 (by decide +kernel)) (Block.ok.part holds35_20 0 3379 (by decide +kernel)))

theorem holds34_20 : Block.ok 22 data34_20 :=
  Block.pass (b := (Block.add (Block.part data35_18 3722 364) (Block.part data35_19 0 3465))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_18 3722 364 (by decide +kernel)) (Block.ok.part holds35_19 0 3465 (by decide +kernel)))

theorem holds34_19 : Block.ok 22 data34_19 :=
  Block.pass (b := (Block.add (Block.part data35_17 3821 265) (Block.part data35_18 0 3722))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_17 3821 265 (by decide +kernel)) (Block.ok.part holds35_18 0 3722 (by decide +kernel)))

theorem holds34_18 : Block.ok 22 data34_18 :=
  Block.pass (b := (Block.add (Block.part data35_16 4042 44) (Block.part data35_17 0 3821))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_16 4042 44 (by decide +kernel)) (Block.ok.part holds35_17 0 3821 (by decide +kernel)))

theorem holds34_17 : Block.ok 22 data34_17 :=
  Block.pass (b := (Block.part data35_16 204 3838)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_16 204 3838 (by decide +kernel))

theorem holds34_16 : Block.ok 22 data34_16 :=
  Block.pass (b := (Block.add (Block.part data35_15 579 3507) (Block.part data35_16 0 204))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_15 579 3507 (by decide +kernel)) (Block.ok.part holds35_16 0 204 (by decide +kernel)))

theorem holds34_15 : Block.ok 22 data34_15 :=
  Block.pass (b := (Block.add (Block.part data35_14 562 3525) (Block.part data35_15 0 579))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_14 562 3525 (by decide +kernel)) (Block.ok.part holds35_15 0 579 (by decide +kernel)))
