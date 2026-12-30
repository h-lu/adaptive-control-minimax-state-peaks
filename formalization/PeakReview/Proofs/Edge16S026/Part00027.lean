module

public import PeakReview.Proofs.Edge16S026.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,210 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_46 : Block.ok 16 data22_46 :=
  Block.pass (b := (Block.add (Block.part data23_43 1084 2933) (Block.part data23_44 0 895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_43 1084 2933 (by decide +kernel)) (Block.ok.part holds23_44 0 895 (by decide +kernel)))

theorem holds22_45 : Block.ok 16 data22_45 :=
  Block.pass (b := (Block.add (Block.part data23_42 1218 2799) (Block.part data23_43 0 1084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_42 1218 2799 (by decide +kernel)) (Block.ok.part holds23_43 0 1084 (by decide +kernel)))

theorem holds22_44 : Block.ok 16 data22_44 :=
  Block.pass (b := (Block.add (Block.part data23_41 1443 2574) (Block.part data23_42 0 1218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_41 1443 2574 (by decide +kernel)) (Block.ok.part holds23_42 0 1218 (by decide +kernel)))

theorem holds22_43 : Block.ok 16 data22_43 :=
  Block.pass (b := (Block.add (Block.part data23_40 1792 2225) (Block.part data23_41 0 1443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_40 1792 2225 (by decide +kernel)) (Block.ok.part holds23_41 0 1443 (by decide +kernel)))

theorem holds22_42 : Block.ok 16 data22_42 :=
  Block.pass (b := (Block.add (Block.part data23_39 2106 1911) (Block.part data23_40 0 1792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_39 2106 1911 (by decide +kernel)) (Block.ok.part holds23_40 0 1792 (by decide +kernel)))

theorem holds22_41 : Block.ok 16 data22_41 :=
  Block.pass (b := (Block.add (Block.part data23_38 2297 1720) (Block.part data23_39 0 2106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_38 2297 1720 (by decide +kernel)) (Block.ok.part holds23_39 0 2106 (by decide +kernel)))

theorem holds22_40 : Block.ok 16 data22_40 :=
  Block.pass (b := (Block.add (Block.part data23_37 2373 1644) (Block.part data23_38 0 2297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_37 2373 1644 (by decide +kernel)) (Block.ok.part holds23_38 0 2297 (by decide +kernel)))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.add (Block.part data23_36 2600 1417) (Block.part data23_37 0 2373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_36 2600 1417 (by decide +kernel)) (Block.ok.part holds23_37 0 2373 (by decide +kernel)))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part data23_35 2807 1210) (Block.part data23_36 0 2600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_35 2807 1210 (by decide +kernel)) (Block.ok.part holds23_36 0 2600 (by decide +kernel)))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part data23_34 3108 909) (Block.part data23_35 0 2807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_34 3108 909 (by decide +kernel)) (Block.ok.part holds23_35 0 2807 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part data23_33 3511 505) (Block.part data23_34 0 3108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_33 3511 505 (by decide +kernel)) (Block.ok.part holds23_34 0 3108 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part data23_32 3820 197) (Block.part data23_33 0 3511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_32 3820 197 (by decide +kernel)) (Block.ok.part holds23_33 0 3511 (by decide +kernel)))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_31 3955 62) (Block.part data23_32 0 3820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 3955 62 (by decide +kernel)) (Block.ok.part holds23_32 0 3820 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.part data23_31 128 3827)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_31 128 3827 (by decide +kernel))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_30 285 3732) (Block.part data23_31 0 128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 285 3732 (by decide +kernel)) (Block.ok.part holds23_31 0 128 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_29 260 3757) (Block.part data23_30 0 285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 260 3757 (by decide +kernel)) (Block.ok.part holds23_30 0 285 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_28 273 3744) (Block.part data23_29 0 260))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_28 273 3744 (by decide +kernel)) (Block.ok.part holds23_29 0 260 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_27 308 3709) (Block.part data23_28 0 273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 308 3709 (by decide +kernel)) (Block.ok.part holds23_28 0 273 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_26 517 3500) (Block.part data23_27 0 308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 517 3500 (by decide +kernel)) (Block.ok.part holds23_27 0 308 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_25 636 3381) (Block.part data23_26 0 517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 636 3381 (by decide +kernel)) (Block.ok.part holds23_26 0 517 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_24 651 3366) (Block.part data23_25 0 636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 651 3366 (by decide +kernel)) (Block.ok.part holds23_25 0 636 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_23 644 3373) (Block.part data23_24 0 651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 644 3373 (by decide +kernel)) (Block.ok.part holds23_24 0 651 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_22 532 3484) (Block.part data23_23 0 644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 532 3484 (by decide +kernel)) (Block.ok.part holds23_23 0 644 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_21 427 3590) (Block.part data23_22 0 532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 427 3590 (by decide +kernel)) (Block.ok.part holds23_22 0 532 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_20 420 3597) (Block.part data23_21 0 427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 420 3597 (by decide +kernel)) (Block.ok.part holds23_21 0 427 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_19 525 3492) (Block.part data23_20 0 420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 525 3492 (by decide +kernel)) (Block.ok.part holds23_20 0 420 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_18 580 3437) (Block.part data23_19 0 525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 580 3437 (by decide +kernel)) (Block.ok.part holds23_19 0 525 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_17 726 3291) (Block.part data23_18 0 580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 726 3291 (by decide +kernel)) (Block.ok.part holds23_18 0 580 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_16 849 3168) (Block.part data23_17 0 726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 849 3168 (by decide +kernel)) (Block.ok.part holds23_17 0 726 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_15 946 3071) (Block.part data23_16 0 849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 946 3071 (by decide +kernel)) (Block.ok.part holds23_16 0 849 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_14 1093 2924) (Block.part data23_15 0 946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 1093 2924 (by decide +kernel)) (Block.ok.part holds23_15 0 946 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_13 1616 2401) (Block.part data23_14 0 1093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 1616 2401 (by decide +kernel)) (Block.ok.part holds23_14 0 1093 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_12 2020 1997) (Block.part data23_13 0 1616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 2020 1997 (by decide +kernel)) (Block.ok.part holds23_13 0 1616 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_11 2266 1750) (Block.part data23_12 0 2020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 2266 1750 (by decide +kernel)) (Block.ok.part holds23_12 0 2020 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_10 2443 1574) (Block.part data23_11 0 2266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 2443 1574 (by decide +kernel)) (Block.ok.part holds23_11 0 2266 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_9 2600 1417) (Block.part data23_10 0 2443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 2600 1417 (by decide +kernel)) (Block.ok.part holds23_10 0 2443 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_8 2961 1056) (Block.part data23_9 0 2600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 2961 1056 (by decide +kernel)) (Block.ok.part holds23_9 0 2600 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_7 3469 548) (Block.part data23_8 0 2961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 3469 548 (by decide +kernel)) (Block.ok.part holds23_8 0 2961 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_6 3918 99) (Block.part data23_7 0 3469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 3918 99 (by decide +kernel)) (Block.ok.part holds23_7 0 3469 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.part data23_6 210 3708)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_6 210 3708 (by decide +kernel))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 599 3418) (Block.part data23_6 0 210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 599 3418 (by decide +kernel)) (Block.ok.part holds23_6 0 210 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 1239 2778) (Block.part data23_5 0 599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1239 2778 (by decide +kernel)) (Block.ok.part holds23_5 0 599 (by decide +kernel)))
