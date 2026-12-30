module

public import PeakReview.Proofs.Edge16S018.Part00020

/-! Terminal root 16. The kernel checks every transition on 166,503 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S018
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_4 2814 1179) (Block.part data24_5 0 2865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 2814 1179 (by decide +kernel)) (Block.ok.part holds24_5 0 2865 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 2878 1114) (Block.part data24_4 0 2814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 2878 1114 (by decide +kernel)) (Block.ok.part holds24_4 0 2814 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 3057 936) (Block.part data24_3 0 2878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 3057 936 (by decide +kernel)) (Block.ok.part holds24_3 0 2878 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 3115 877) (Block.part data24_2 0 3057))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 3115 877 (by decide +kernel)) (Block.ok.part holds24_2 0 3057 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 3522 470) (Block.part data24_1 0 3115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3522 470 (by decide +kernel)) (Block.ok.part holds24_1 0 3115 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 3522)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 3522 (by decide +kernel))

theorem holds22_47 : Block.ok 16 data22_47 :=
  Block.pass (b := (Block.part data23_43 691 3339)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_43 691 3339 (by decide +kernel))

theorem holds22_46 : Block.ok 16 data22_46 :=
  Block.pass (b := (Block.add (Block.part data23_42 1383 2646) (Block.part data23_43 0 691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_42 1383 2646 (by decide +kernel)) (Block.ok.part holds23_43 0 691 (by decide +kernel)))

theorem holds22_45 : Block.ok 16 data22_45 :=
  Block.pass (b := (Block.add (Block.part data23_41 1609 2420) (Block.part data23_42 0 1383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_41 1609 2420 (by decide +kernel)) (Block.ok.part holds23_42 0 1383 (by decide +kernel)))

theorem holds22_44 : Block.ok 16 data22_44 :=
  Block.pass (b := (Block.add (Block.part data23_40 2020 2009) (Block.part data23_41 0 1609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_40 2020 2009 (by decide +kernel)) (Block.ok.part holds23_41 0 1609 (by decide +kernel)))

theorem holds22_43 : Block.ok 16 data22_43 :=
  Block.pass (b := (Block.add (Block.part data23_39 2492 1537) (Block.part data23_40 0 2020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_39 2492 1537 (by decide +kernel)) (Block.ok.part holds23_40 0 2020 (by decide +kernel)))

theorem holds22_42 : Block.ok 16 data22_42 :=
  Block.pass (b := (Block.add (Block.part data23_38 3141 888) (Block.part data23_39 0 2492))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_38 3141 888 (by decide +kernel)) (Block.ok.part holds23_39 0 2492 (by decide +kernel)))

theorem holds22_41 : Block.ok 16 data22_41 :=
  Block.pass (b := (Block.add (Block.part data23_37 3533 496) (Block.part data23_38 0 3141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_37 3533 496 (by decide +kernel)) (Block.ok.part holds23_38 0 3141 (by decide +kernel)))

theorem holds22_40 : Block.ok 16 data22_40 :=
  Block.pass (b := (Block.add (Block.part data23_36 3795 234) (Block.part data23_37 0 3533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_36 3795 234 (by decide +kernel)) (Block.ok.part holds23_37 0 3533 (by decide +kernel)))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.part data23_36 10 3785)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_36 10 3785 (by decide +kernel))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part data23_35 431 3598) (Block.part data23_36 0 10))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_35 431 3598 (by decide +kernel)) (Block.ok.part holds23_36 0 10 (by decide +kernel)))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part data23_34 770 3259) (Block.part data23_35 0 431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_34 770 3259 (by decide +kernel)) (Block.ok.part holds23_35 0 431 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part data23_33 1271 2758) (Block.part data23_34 0 770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_33 1271 2758 (by decide +kernel)) (Block.ok.part holds23_34 0 770 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part data23_32 1707 2322) (Block.part data23_33 0 1271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_32 1707 2322 (by decide +kernel)) (Block.ok.part holds23_33 0 1271 (by decide +kernel)))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_31 2140 1889) (Block.part data23_32 0 1707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 2140 1889 (by decide +kernel)) (Block.ok.part holds23_32 0 1707 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part data23_30 2537 1492) (Block.part data23_31 0 2140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 2537 1492 (by decide +kernel)) (Block.ok.part holds23_31 0 2140 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_29 2859 1170) (Block.part data23_30 0 2537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 2859 1170 (by decide +kernel)) (Block.ok.part holds23_30 0 2537 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_28 3145 884) (Block.part data23_29 0 2859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_28 3145 884 (by decide +kernel)) (Block.ok.part holds23_29 0 2859 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_27 3576 453) (Block.part data23_28 0 3145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 3576 453 (by decide +kernel)) (Block.ok.part holds23_28 0 3145 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.part data23_27 168 3408)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_27 168 3408 (by decide +kernel))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_26 665 3364) (Block.part data23_27 0 168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 665 3364 (by decide +kernel)) (Block.ok.part holds23_27 0 168 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_25 942 3087) (Block.part data23_26 0 665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 942 3087 (by decide +kernel)) (Block.ok.part holds23_26 0 665 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_24 1259 2770) (Block.part data23_25 0 942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 1259 2770 (by decide +kernel)) (Block.ok.part holds23_25 0 942 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_23 1537 2492) (Block.part data23_24 0 1259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 1537 2492 (by decide +kernel)) (Block.ok.part holds23_24 0 1259 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_22 1858 2171) (Block.part data23_23 0 1537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 1858 2171 (by decide +kernel)) (Block.ok.part holds23_23 0 1537 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_21 2165 1865) (Block.part data23_22 0 1858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 2165 1865 (by decide +kernel)) (Block.ok.part holds23_22 0 1858 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_20 2669 1360) (Block.part data23_21 0 2165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 2669 1360 (by decide +kernel)) (Block.ok.part holds23_21 0 2165 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_19 2993 1036) (Block.part data23_20 0 2669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 2993 1036 (by decide +kernel)) (Block.ok.part holds23_20 0 2669 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_18 3341 688) (Block.part data23_19 0 2993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 3341 688 (by decide +kernel)) (Block.ok.part holds23_19 0 2993 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_17 3520 509) (Block.part data23_18 0 3341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 3520 509 (by decide +kernel)) (Block.ok.part holds23_18 0 3341 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_16 3746 283) (Block.part data23_17 0 3520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 3746 283 (by decide +kernel)) (Block.ok.part holds23_17 0 3520 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_15 3980 49) (Block.part data23_16 0 3746))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 3980 49 (by decide +kernel)) (Block.ok.part holds23_16 0 3746 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.part data23_15 259 3721)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_15 259 3721 (by decide +kernel))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_14 637 3392) (Block.part data23_15 0 259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 637 3392 (by decide +kernel)) (Block.ok.part holds23_15 0 259 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_13 1054 2975) (Block.part data23_14 0 637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 1054 2975 (by decide +kernel)) (Block.ok.part holds23_14 0 637 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_12 1346 2683) (Block.part data23_13 0 1054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 1346 2683 (by decide +kernel)) (Block.ok.part holds23_13 0 1054 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_11 1659 2370) (Block.part data23_12 0 1346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 1659 2370 (by decide +kernel)) (Block.ok.part holds23_12 0 1346 (by decide +kernel)))
