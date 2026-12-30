module

public import PeakReview.Proofs.Edge16S080.Part00013

/-! Terminal root 16. The kernel checks every transition on 166,615 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 2557 1427) (Block.part data24_3 0 2443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 2557 1427 (by decide +kernel)) (Block.ok.part holds24_3 0 2443 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 2710 1274) (Block.part data24_2 0 2557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 2710 1274 (by decide +kernel)) (Block.ok.part holds24_2 0 2557 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 3057 927) (Block.part data24_1 0 2710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3057 927 (by decide +kernel)) (Block.ok.part holds24_1 0 2710 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 3057)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 3057 (by decide +kernel))

theorem holds22_45 : Block.ok 16 data22_45 :=
  Block.pass (b := (Block.part data23_41 219 3793)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_41 219 3793 (by decide +kernel))

theorem holds22_44 : Block.ok 16 data22_44 :=
  Block.pass (b := (Block.add (Block.part data23_40 348 3664) (Block.part data23_41 0 219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_40 348 3664 (by decide +kernel)) (Block.ok.part holds23_41 0 219 (by decide +kernel)))

theorem holds22_43 : Block.ok 16 data22_43 :=
  Block.pass (b := (Block.add (Block.part data23_39 549 3462) (Block.part data23_40 0 348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_39 549 3462 (by decide +kernel)) (Block.ok.part holds23_40 0 348 (by decide +kernel)))

theorem holds22_42 : Block.ok 16 data22_42 :=
  Block.pass (b := (Block.add (Block.part data23_38 744 3268) (Block.part data23_39 0 549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_38 744 3268 (by decide +kernel)) (Block.ok.part holds23_39 0 549 (by decide +kernel)))

theorem holds22_41 : Block.ok 16 data22_41 :=
  Block.pass (b := (Block.add (Block.part data23_37 930 3082) (Block.part data23_38 0 744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_37 930 3082 (by decide +kernel)) (Block.ok.part holds23_38 0 744 (by decide +kernel)))

theorem holds22_40 : Block.ok 16 data22_40 :=
  Block.pass (b := (Block.add (Block.part data23_36 1097 2914) (Block.part data23_37 0 930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_36 1097 2914 (by decide +kernel)) (Block.ok.part holds23_37 0 930 (by decide +kernel)))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.add (Block.part data23_35 1236 2776) (Block.part data23_36 0 1097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_35 1236 2776 (by decide +kernel)) (Block.ok.part holds23_36 0 1097 (by decide +kernel)))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part data23_34 1420 2592) (Block.part data23_35 0 1236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_34 1420 2592 (by decide +kernel)) (Block.ok.part holds23_35 0 1236 (by decide +kernel)))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part data23_33 1605 2406) (Block.part data23_34 0 1420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_33 1605 2406 (by decide +kernel)) (Block.ok.part holds23_34 0 1420 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part data23_32 1850 2162) (Block.part data23_33 0 1605))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_32 1850 2162 (by decide +kernel)) (Block.ok.part holds23_33 0 1605 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part data23_31 2100 1912) (Block.part data23_32 0 1850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 2100 1912 (by decide +kernel)) (Block.ok.part holds23_32 0 1850 (by decide +kernel)))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_30 2320 1691) (Block.part data23_31 0 2100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 2320 1691 (by decide +kernel)) (Block.ok.part holds23_31 0 2100 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part data23_29 2471 1541) (Block.part data23_30 0 2320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 2471 1541 (by decide +kernel)) (Block.ok.part holds23_30 0 2320 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_28 2517 1495) (Block.part data23_29 0 2471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_28 2517 1495 (by decide +kernel)) (Block.ok.part holds23_29 0 2471 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_27 2549 1462) (Block.part data23_28 0 2517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 2549 1462 (by decide +kernel)) (Block.ok.part holds23_28 0 2517 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_26 2670 1342) (Block.part data23_27 0 2549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 2670 1342 (by decide +kernel)) (Block.ok.part holds23_27 0 2549 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_25 2811 1201) (Block.part data23_26 0 2670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 2811 1201 (by decide +kernel)) (Block.ok.part holds23_26 0 2670 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_24 2896 1115) (Block.part data23_25 0 2811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 2896 1115 (by decide +kernel)) (Block.ok.part holds23_25 0 2811 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_23 3012 1000) (Block.part data23_24 0 2896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 3012 1000 (by decide +kernel)) (Block.ok.part holds23_24 0 2896 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_22 3067 945) (Block.part data23_23 0 3012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 3067 945 (by decide +kernel)) (Block.ok.part holds23_23 0 3012 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_21 3113 898) (Block.part data23_22 0 3067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 3113 898 (by decide +kernel)) (Block.ok.part holds23_22 0 3067 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_20 3143 869) (Block.part data23_21 0 3113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 3143 869 (by decide +kernel)) (Block.ok.part holds23_21 0 3113 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_19 3300 712) (Block.part data23_20 0 3143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 3300 712 (by decide +kernel)) (Block.ok.part holds23_20 0 3143 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_18 3444 567) (Block.part data23_19 0 3300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 3444 567 (by decide +kernel)) (Block.ok.part holds23_19 0 3300 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_17 3518 494) (Block.part data23_18 0 3444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 3518 494 (by decide +kernel)) (Block.ok.part holds23_18 0 3444 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_16 3559 453) (Block.part data23_17 0 3518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 3559 453 (by decide +kernel)) (Block.ok.part holds23_17 0 3518 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_15 3612 399) (Block.part data23_16 0 3559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 3612 399 (by decide +kernel)) (Block.ok.part holds23_16 0 3559 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_14 3661 351) (Block.part data23_15 0 3612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 3661 351 (by decide +kernel)) (Block.ok.part holds23_15 0 3612 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_13 3814 198) (Block.part data23_14 0 3661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 3814 198 (by decide +kernel)) (Block.ok.part holds23_14 0 3661 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_12 3981 30) (Block.part data23_13 0 3814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 3981 30 (by decide +kernel)) (Block.ok.part holds23_13 0 3814 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.part data23_12 223 3758)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_12 223 3758 (by decide +kernel))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_11 444 3568) (Block.part data23_12 0 223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 444 3568 (by decide +kernel)) (Block.ok.part holds23_12 0 223 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_10 764 3248) (Block.part data23_11 0 444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 764 3248 (by decide +kernel)) (Block.ok.part holds23_11 0 444 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_9 1159 2852) (Block.part data23_10 0 764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 1159 2852 (by decide +kernel)) (Block.ok.part holds23_10 0 764 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_8 1733 2279) (Block.part data23_9 0 1159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 1733 2279 (by decide +kernel)) (Block.ok.part holds23_9 0 1159 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_7 2374 1638) (Block.part data23_8 0 1733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 2374 1638 (by decide +kernel)) (Block.ok.part holds23_8 0 1733 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_6 3109 902) (Block.part data23_7 0 2374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 3109 902 (by decide +kernel)) (Block.ok.part holds23_7 0 2374 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_5 3822 190) (Block.part data23_6 0 3109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 3822 190 (by decide +kernel)) (Block.ok.part holds23_6 0 3109 (by decide +kernel)))
