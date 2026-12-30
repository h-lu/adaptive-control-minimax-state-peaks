module

public import PeakReview.Proofs.Edge16S095.Part00062

/-! Terminal root 16. The kernel checks every transition on 167,578 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S095
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_35 1150 2838) (Block.part data18_36 0 1971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 1150 2838 (by decide +kernel)) (Block.ok.part holds18_36 0 1971 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_34 320 3669) (Block.part data18_35 0 1150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 320 3669 (by decide +kernel)) (Block.ok.part holds18_35 0 1150 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_32 3654 334) (Block.add data18_33 (Block.part data18_34 0 320)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 3654 334 (by decide +kernel)) (Block.ok.add holds18_33 (Block.ok.part holds18_34 0 320 (by decide +kernel))))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_31 2981 1008) (Block.part data18_32 0 3654))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 2981 1008 (by decide +kernel)) (Block.ok.part holds18_32 0 3654 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_30 2298 1691) (Block.part data18_31 0 2981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 2298 1691 (by decide +kernel)) (Block.ok.part holds18_31 0 2981 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_29 1668 2320) (Block.part data18_30 0 2298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 1668 2320 (by decide +kernel)) (Block.ok.part holds18_30 0 2298 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_28 1124 2865) (Block.part data18_29 0 1668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 1124 2865 (by decide +kernel)) (Block.ok.part holds18_29 0 1668 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_27 387 3602) (Block.part data18_28 0 1124))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 387 3602 (by decide +kernel)) (Block.ok.part holds18_28 0 1124 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_25 3691 298) (Block.add data18_26 (Block.part data18_27 0 387)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 3691 298 (by decide +kernel)) (Block.ok.add holds18_26 (Block.ok.part holds18_27 0 387 (by decide +kernel))))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_24 3102 887) (Block.part data18_25 0 3691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 3102 887 (by decide +kernel)) (Block.ok.part holds18_25 0 3691 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_23 2424 1564) (Block.part data18_24 0 3102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 2424 1564 (by decide +kernel)) (Block.ok.part holds18_24 0 3102 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_22 1793 2196) (Block.part data18_23 0 2424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 1793 2196 (by decide +kernel)) (Block.ok.part holds18_23 0 2424 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_21 1250 2739) (Block.part data18_22 0 1793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 1250 2739 (by decide +kernel)) (Block.ok.part holds18_22 0 1793 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_20 867 3121) (Block.part data18_21 0 1250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 867 3121 (by decide +kernel)) (Block.ok.part holds18_21 0 1250 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_19 220 3769) (Block.part data18_20 0 867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 220 3769 (by decide +kernel)) (Block.ok.part holds18_20 0 867 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_17 3784 204) (Block.add data18_18 (Block.part data18_19 0 220)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 3784 204 (by decide +kernel)) (Block.ok.add holds18_18 (Block.ok.part holds18_19 0 220 (by decide +kernel))))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_16 3362 627) (Block.part data18_17 0 3784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 3362 627 (by decide +kernel)) (Block.ok.part holds18_17 0 3784 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_15 2752 1237) (Block.part data18_16 0 3362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 2752 1237 (by decide +kernel)) (Block.ok.part holds18_16 0 3362 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_14 2234 1754) (Block.part data18_15 0 2752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 2234 1754 (by decide +kernel)) (Block.ok.part holds18_15 0 2752 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_13 1936 2053) (Block.part data18_14 0 2234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 1936 2053 (by decide +kernel)) (Block.ok.part holds18_14 0 2234 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_12 1688 2301) (Block.part data18_13 0 1936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 1688 2301 (by decide +kernel)) (Block.ok.part holds18_13 0 1936 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_11 1369 2619) (Block.part data18_12 0 1688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 1369 2619 (by decide +kernel)) (Block.ok.part holds18_12 0 1688 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_10 1184 2805) (Block.part data18_11 0 1369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 1184 2805 (by decide +kernel)) (Block.ok.part holds18_11 0 1369 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_9 905 3084) (Block.part data18_10 0 1184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 905 3084 (by decide +kernel)) (Block.ok.part holds18_10 0 1184 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_8 692 3296) (Block.part data18_9 0 905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 692 3296 (by decide +kernel)) (Block.ok.part holds18_9 0 905 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 429 3560) (Block.part data18_8 0 692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 429 3560 (by decide +kernel)) (Block.ok.part holds18_8 0 692 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 250 3739) (Block.part data18_7 0 429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 250 3739 (by decide +kernel)) (Block.ok.part holds18_7 0 429 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 262 3726) (Block.part data18_6 0 250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 262 3726 (by decide +kernel)) (Block.ok.part holds18_6 0 250 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 173 3816) (Block.part data18_5 0 262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 173 3816 (by decide +kernel)) (Block.ok.part holds18_5 0 262 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 109 3880) (Block.part data18_4 0 173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 109 3880 (by decide +kernel)) (Block.ok.part holds18_4 0 173 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 23 3965) (Block.part data18_3 0 109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 23 3965 (by decide +kernel)) (Block.ok.part holds18_3 0 109 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 5 3984) (Block.part data18_2 0 23))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 5 3984 (by decide +kernel)) (Block.ok.part holds18_2 0 23 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 5))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 5 (by decide +kernel)))

theorem holds16_35 : Block.ok 16 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_44 2512 1487) data17_45)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_44 2512 1487 (by decide +kernel)) holds17_45)

theorem holds16_34 : Block.ok 16 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_43 1071 2927) (Block.part data17_44 0 2512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_43 1071 2927 (by decide +kernel)) (Block.ok.part holds17_44 0 2512 (by decide +kernel)))

theorem holds16_33 : Block.ok 16 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_41 3672 326) (Block.add data17_42 (Block.part data17_43 0 1071)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_41 3672 326 (by decide +kernel)) (Block.ok.add holds17_42 (Block.ok.part holds17_43 0 1071 (by decide +kernel))))

theorem holds16_32 : Block.ok 16 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_40 2386 1613) (Block.part data17_41 0 3672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_40 2386 1613 (by decide +kernel)) (Block.ok.part holds17_41 0 3672 (by decide +kernel)))

theorem holds16_31 : Block.ok 16 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_39 1003 2996) (Block.part data17_40 0 2386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 1003 2996 (by decide +kernel)) (Block.ok.part holds17_40 0 2386 (by decide +kernel)))

theorem holds16_30 : Block.ok 16 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_37 3644 355) (Block.add data17_38 (Block.part data17_39 0 1003)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 3644 355 (by decide +kernel)) (Block.ok.add holds17_38 (Block.ok.part holds17_39 0 1003 (by decide +kernel))))

theorem holds16_29 : Block.ok 16 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_36 2448 1550) (Block.part data17_37 0 3644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 2448 1550 (by decide +kernel)) (Block.ok.part holds17_37 0 3644 (by decide +kernel)))

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_35 1035 2964) (Block.part data17_36 0 2448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 1035 2964 (by decide +kernel)) (Block.ok.part holds17_36 0 2448 (by decide +kernel)))

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_33 3887 111) (Block.add data17_34 (Block.part data17_35 0 1035)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 3887 111 (by decide +kernel)) (Block.ok.add holds17_34 (Block.ok.part holds17_35 0 1035 (by decide +kernel))))
