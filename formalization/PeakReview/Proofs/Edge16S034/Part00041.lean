module

public import PeakReview.Proofs.Edge16S034.Part00034

/-! Terminal root 16. The kernel checks every transition on 168,054 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S034
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_15 2380 1549) (Block.part data23_16 0 2371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 2380 1549 (by decide +kernel)) (Block.ok.part holds23_16 0 2371 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_14 2284 1645) (Block.part data23_15 0 2380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 2284 1645 (by decide +kernel)) (Block.ok.part holds23_15 0 2380 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_13 2317 1612) (Block.part data23_14 0 2284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 2317 1612 (by decide +kernel)) (Block.ok.part holds23_14 0 2284 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_12 2295 1634) (Block.part data23_13 0 2317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 2295 1634 (by decide +kernel)) (Block.ok.part holds23_13 0 2317 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_11 2232 1697) (Block.part data23_12 0 2295))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 2232 1697 (by decide +kernel)) (Block.ok.part holds23_12 0 2295 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_10 2253 1676) (Block.part data23_11 0 2232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 2253 1676 (by decide +kernel)) (Block.ok.part holds23_11 0 2232 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_9 2126 1803) (Block.part data23_10 0 2253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 2126 1803 (by decide +kernel)) (Block.ok.part holds23_10 0 2253 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_8 2118 1811) (Block.part data23_9 0 2126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 2118 1811 (by decide +kernel)) (Block.ok.part holds23_9 0 2126 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_7 2043 1886) (Block.part data23_8 0 2118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 2043 1886 (by decide +kernel)) (Block.ok.part holds23_8 0 2118 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_6 2089 1840) (Block.part data23_7 0 2043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 2089 1840 (by decide +kernel)) (Block.ok.part holds23_7 0 2043 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 2342 1587) (Block.part data23_6 0 2089))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2342 1587 (by decide +kernel)) (Block.ok.part holds23_6 0 2089 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 2478 1451) (Block.part data23_5 0 2342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 2478 1451 (by decide +kernel)) (Block.ok.part holds23_5 0 2342 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 2539 1390) (Block.part data23_4 0 2478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2539 1390 (by decide +kernel)) (Block.ok.part holds23_4 0 2478 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 2789 1140) (Block.part data23_3 0 2539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2789 1140 (by decide +kernel)) (Block.ok.part holds23_3 0 2539 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 3086 843) (Block.part data23_2 0 2789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3086 843 (by decide +kernel)) (Block.ok.part holds23_2 0 2789 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3558 371) (Block.part data23_1 0 3086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3558 371 (by decide +kernel)) (Block.ok.part holds23_1 0 3086 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3558)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3558 (by decide +kernel))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.part data22_39 464 3563)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_39 464 3563 (by decide +kernel))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_38 954 3072) (Block.part data22_39 0 464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 954 3072 (by decide +kernel)) (Block.ok.part holds22_39 0 464 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_37 1325 2702) (Block.part data22_38 0 954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 1325 2702 (by decide +kernel)) (Block.ok.part holds22_38 0 954 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_36 1756 2270) (Block.part data22_37 0 1325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 1756 2270 (by decide +kernel)) (Block.ok.part holds22_37 0 1325 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_35 2175 1852) (Block.part data22_36 0 1756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 2175 1852 (by decide +kernel)) (Block.ok.part holds22_36 0 1756 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_34 2567 1459) (Block.part data22_35 0 2175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 2567 1459 (by decide +kernel)) (Block.ok.part holds22_35 0 2175 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_33 2996 1031) (Block.part data22_34 0 2567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 2996 1031 (by decide +kernel)) (Block.ok.part holds22_34 0 2567 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_32 3372 654) (Block.part data22_33 0 2996))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 3372 654 (by decide +kernel)) (Block.ok.part holds22_33 0 2996 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_31 3747 280) (Block.part data22_32 0 3372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 3747 280 (by decide +kernel)) (Block.ok.part holds22_32 0 3372 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.part data22_31 94 3653)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_31 94 3653 (by decide +kernel))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_30 475 3551) (Block.part data22_31 0 94))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 475 3551 (by decide +kernel)) (Block.ok.part holds22_31 0 94 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_29 664 3363) (Block.part data22_30 0 475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 664 3363 (by decide +kernel)) (Block.ok.part holds22_30 0 475 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_28 992 3034) (Block.part data22_29 0 664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 992 3034 (by decide +kernel)) (Block.ok.part holds22_29 0 664 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_27 1341 2686) (Block.part data22_28 0 992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 1341 2686 (by decide +kernel)) (Block.ok.part holds22_28 0 992 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_26 1706 2320) (Block.part data22_27 0 1341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 1706 2320 (by decide +kernel)) (Block.ok.part holds22_27 0 1341 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_25 2129 1898) (Block.part data22_26 0 1706))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 2129 1898 (by decide +kernel)) (Block.ok.part holds22_26 0 1706 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_24 2558 1468) (Block.part data22_25 0 2129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 2558 1468 (by decide +kernel)) (Block.ok.part holds22_25 0 2129 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_23 2809 1218) (Block.part data22_24 0 2558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 2809 1218 (by decide +kernel)) (Block.ok.part holds22_24 0 2558 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_22 2939 1087) (Block.part data22_23 0 2809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 2939 1087 (by decide +kernel)) (Block.ok.part holds22_23 0 2809 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_21 3143 884) (Block.part data22_22 0 2939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 3143 884 (by decide +kernel)) (Block.ok.part holds22_22 0 2939 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_20 3380 646) (Block.part data22_21 0 3143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 3380 646 (by decide +kernel)) (Block.ok.part holds22_21 0 3143 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_19 3685 341) (Block.part data22_20 0 3380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 3685 341 (by decide +kernel)) (Block.ok.part holds22_20 0 3380 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_18 3896 131) (Block.part data22_19 0 3685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 3896 131 (by decide +kernel)) (Block.ok.part holds22_19 0 3685 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_17 4009 17) (Block.part data22_18 0 3896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 4009 17 (by decide +kernel)) (Block.ok.part holds22_18 0 3896 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.part data22_17 235 3774)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_17 235 3774 (by decide +kernel))
