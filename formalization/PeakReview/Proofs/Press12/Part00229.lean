module

public import PeakReview.Proofs.Press12.Part00223

/-! Terminal root 12. The kernel checks every transition on 146,359 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds28_31 : Block.ok 12 data28_31 :=
  Block.pass (b := (Block.add (Block.part data29_39 2085 1938) (Block.part data29_40 0 3161))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_39 2085 1938 (by decide +kernel)) (Block.ok.part holds29_40 0 3161 (by decide +kernel)))

theorem holds28_30 : Block.ok 12 data28_30 :=
  Block.pass (b := (Block.add (Block.part data29_38 973 3050) (Block.part data29_39 0 2085))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_38 973 3050 (by decide +kernel)) (Block.ok.part holds29_39 0 2085 (by decide +kernel)))

theorem holds28_29 : Block.ok 12 data28_29 :=
  Block.pass (b := (Block.add (Block.part data29_36 3900 124) (Block.add data29_37 (Block.part data29_38 0 973)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_36 3900 124 (by decide +kernel)) (Block.ok.add holds29_37 (Block.ok.part holds29_38 0 973 (by decide +kernel))))

theorem holds28_28 : Block.ok 12 data28_28 :=
  Block.pass (b := (Block.add (Block.part data29_35 2804 1219) (Block.part data29_36 0 3900))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_35 2804 1219 (by decide +kernel)) (Block.ok.part holds29_36 0 3900 (by decide +kernel)))

theorem holds28_27 : Block.ok 12 data28_27 :=
  Block.pass (b := (Block.add (Block.part data29_34 1750 2273) (Block.part data29_35 0 2804))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_34 1750 2273 (by decide +kernel)) (Block.ok.part holds29_35 0 2804 (by decide +kernel)))

theorem holds28_26 : Block.ok 12 data28_26 :=
  Block.pass (b := (Block.add (Block.part data29_33 669 3354) (Block.part data29_34 0 1750))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_33 669 3354 (by decide +kernel)) (Block.ok.part holds29_34 0 1750 (by decide +kernel)))

theorem holds28_25 : Block.ok 12 data28_25 :=
  Block.pass (b := (Block.add (Block.part data29_31 3712 311) (Block.add data29_32 (Block.part data29_33 0 669)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_31 3712 311 (by decide +kernel)) (Block.ok.add holds29_32 (Block.ok.part holds29_33 0 669 (by decide +kernel))))

theorem holds28_24 : Block.ok 12 data28_24 :=
  Block.pass (b := (Block.add (Block.part data29_30 2716 1307) (Block.part data29_31 0 3712))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_30 2716 1307 (by decide +kernel)) (Block.ok.part holds29_31 0 3712 (by decide +kernel)))

theorem holds28_23 : Block.ok 12 data28_23 :=
  Block.pass (b := (Block.add (Block.part data29_29 1685 2339) (Block.part data29_30 0 2716))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_29 1685 2339 (by decide +kernel)) (Block.ok.part holds29_30 0 2716 (by decide +kernel)))

theorem holds28_22 : Block.ok 12 data28_22 :=
  Block.pass (b := (Block.add (Block.part data29_28 616 3407) (Block.part data29_29 0 1685))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_28 616 3407 (by decide +kernel)) (Block.ok.part holds29_29 0 1685 (by decide +kernel)))

theorem holds28_21 : Block.ok 12 data28_21 :=
  Block.pass (b := (Block.add (Block.part data29_26 3607 416) (Block.add data29_27 (Block.part data29_28 0 616)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_26 3607 416 (by decide +kernel)) (Block.ok.add holds29_27 (Block.ok.part holds29_28 0 616 (by decide +kernel))))

theorem holds28_20 : Block.ok 12 data28_20 :=
  Block.pass (b := (Block.add (Block.part data29_25 2438 1586) (Block.part data29_26 0 3607))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_25 2438 1586 (by decide +kernel)) (Block.ok.part holds29_26 0 3607 (by decide +kernel)))

theorem holds28_19 : Block.ok 12 data28_19 :=
  Block.pass (b := (Block.add (Block.part data29_24 1255 2768) (Block.part data29_25 0 2438))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_24 1255 2768 (by decide +kernel)) (Block.ok.part holds29_25 0 2438 (by decide +kernel)))

theorem holds28_18 : Block.ok 12 data28_18 :=
  Block.pass (b := (Block.add (Block.part data29_22 4006 17) (Block.add data29_23 (Block.part data29_24 0 1255)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_22 4006 17 (by decide +kernel)) (Block.ok.add holds29_23 (Block.ok.part holds29_24 0 1255 (by decide +kernel))))

theorem holds28_17 : Block.ok 12 data28_17 :=
  Block.pass (b := (Block.add (Block.part data29_21 2909 1115) (Block.part data29_22 0 4006))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_21 2909 1115 (by decide +kernel)) (Block.ok.part holds29_22 0 4006 (by decide +kernel)))

theorem holds28_16 : Block.ok 12 data28_16 :=
  Block.pass (b := (Block.add (Block.part data29_20 1891 2132) (Block.part data29_21 0 2909))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_20 1891 2132 (by decide +kernel)) (Block.ok.part holds29_21 0 2909 (by decide +kernel)))

theorem holds28_15 : Block.ok 12 data28_15 :=
  Block.pass (b := (Block.add (Block.part data29_19 837 3186) (Block.part data29_20 0 1891))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_19 837 3186 (by decide +kernel)) (Block.ok.part holds29_20 0 1891 (by decide +kernel)))

theorem holds28_14 : Block.ok 12 data28_14 :=
  Block.pass (b := (Block.add (Block.part data29_17 3751 272) (Block.add data29_18 (Block.part data29_19 0 837)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_17 3751 272 (by decide +kernel)) (Block.ok.add holds29_18 (Block.ok.part holds29_19 0 837 (by decide +kernel))))

theorem holds28_13 : Block.ok 12 data28_13 :=
  Block.pass (b := (Block.add (Block.part data29_16 2557 1466) (Block.part data29_17 0 3751))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_16 2557 1466 (by decide +kernel)) (Block.ok.part holds29_17 0 3751 (by decide +kernel)))

theorem holds28_12 : Block.ok 12 data28_12 :=
  Block.pass (b := (Block.add (Block.part data29_15 1376 2647) (Block.part data29_16 0 2557))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_15 1376 2647 (by decide +kernel)) (Block.ok.part holds29_16 0 2557 (by decide +kernel)))

theorem holds28_11 : Block.ok 12 data28_11 :=
  Block.pass (b := (Block.add (Block.part data29_14 85 3939) (Block.part data29_15 0 1376))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_14 85 3939 (by decide +kernel)) (Block.ok.part holds29_15 0 1376 (by decide +kernel)))

theorem holds28_10 : Block.ok 12 data28_10 :=
  Block.pass (b := (Block.add (Block.part data29_12 2780 1243) (Block.add data29_13 (Block.part data29_14 0 85)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_12 2780 1243 (by decide +kernel)) (Block.ok.add holds29_13 (Block.ok.part holds29_14 0 85 (by decide +kernel))))

theorem holds28_9 : Block.ok 12 data28_9 :=
  Block.pass (b := (Block.add (Block.part data29_11 1501 2522) (Block.part data29_12 0 2780))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_11 1501 2522 (by decide +kernel)) (Block.ok.part holds29_12 0 2780 (by decide +kernel)))

theorem holds28_8 : Block.ok 12 data28_8 :=
  Block.pass (b := (Block.add (Block.part data29_10 303 3721) (Block.part data29_11 0 1501))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_10 303 3721 (by decide +kernel)) (Block.ok.part holds29_11 0 1501 (by decide +kernel)))

theorem holds28_7 : Block.ok 12 data28_7 :=
  Block.pass (b := (Block.add (Block.part data29_8 3278 745) (Block.add data29_9 (Block.part data29_10 0 303)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_8 3278 745 (by decide +kernel)) (Block.ok.add holds29_9 (Block.ok.part holds29_10 0 303 (by decide +kernel))))

theorem holds28_6 : Block.ok 12 data28_6 :=
  Block.pass (b := (Block.add (Block.part data29_7 2220 1804) (Block.part data29_8 0 3278))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_7 2220 1804 (by decide +kernel)) (Block.ok.part holds29_8 0 3278 (by decide +kernel)))

theorem holds28_5 : Block.ok 12 data28_5 :=
  Block.pass (b := (Block.add (Block.part data29_6 1067 2956) (Block.part data29_7 0 2220))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_6 1067 2956 (by decide +kernel)) (Block.ok.part holds29_7 0 2220 (by decide +kernel)))

theorem holds28_4 : Block.ok 12 data28_4 :=
  Block.pass (b := (Block.add (Block.part data29_5 41 3982) (Block.part data29_6 0 1067))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_5 41 3982 (by decide +kernel)) (Block.ok.part holds29_6 0 1067 (by decide +kernel)))

theorem holds28_3 : Block.ok 12 data28_3 :=
  Block.pass (b := (Block.add (Block.part data29_3 3028 996) (Block.add data29_4 (Block.part data29_5 0 41)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_3 3028 996 (by decide +kernel)) (Block.ok.add holds29_4 (Block.ok.part holds29_5 0 41 (by decide +kernel))))

theorem holds28_2 : Block.ok 12 data28_2 :=
  Block.pass (b := (Block.add (Block.part data29_2 1940 2083) (Block.part data29_3 0 3028))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_2 1940 2083 (by decide +kernel)) (Block.ok.part holds29_3 0 3028 (by decide +kernel)))

theorem holds28_1 : Block.ok 12 data28_1 :=
  Block.pass (b := (Block.add (Block.part data29_1 961 3062) (Block.part data29_2 0 1940))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_1 961 3062 (by decide +kernel)) (Block.ok.part holds29_2 0 1940 (by decide +kernel)))

theorem holds28_0 : Block.ok 12 data28_0 :=
  Block.pass (b := (Block.add data29_0 (Block.part data29_1 0 961))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add holds29_0 (Block.ok.part holds29_1 0 961 (by decide +kernel)))

theorem holds27_30 : Block.ok 12 data27_30 :=
  Block.pass (b := (Block.add (Block.part data28_38 3216 861) data28_39)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_38 3216 861 (by decide +kernel)) holds28_39)

theorem holds27_29 : Block.ok 12 data27_29 :=
  Block.pass (b := (Block.add (Block.part data28_37 2253 1824) (Block.part data28_38 0 3216))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_37 2253 1824 (by decide +kernel)) (Block.ok.part holds28_38 0 3216 (by decide +kernel)))

theorem holds27_28 : Block.ok 12 data27_28 :=
  Block.pass (b := (Block.add (Block.part data28_36 1120 2957) (Block.part data28_37 0 2253))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_36 1120 2957 (by decide +kernel)) (Block.ok.part holds28_37 0 2253 (by decide +kernel)))

theorem holds27_27 : Block.ok 12 data27_27 :=
  Block.pass (b := (Block.add (Block.part data28_35 70 4007) (Block.part data28_36 0 1120))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_35 70 4007 (by decide +kernel)) (Block.ok.part holds28_36 0 1120 (by decide +kernel)))
