module

public import PeakReview.Proofs.Press8.Part00254

/-! Terminal root 8. The kernel checks every transition on 147,054 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds29_35 : Block.ok 8 data29_35 :=
  Block.pass (b := (Block.add (Block.part data30_42 254 3762) (Block.part data30_43 0 1253))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_42 254 3762 (by decide +kernel)) (Block.ok.part holds30_43 0 1253 (by decide +kernel)))

theorem holds29_34 : Block.ok 8 data29_34 :=
  Block.pass (b := (Block.add (Block.part data30_40 3180 836) (Block.add data30_41 (Block.part data30_42 0 254)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_40 3180 836 (by decide +kernel)) (Block.ok.add holds30_41 (Block.ok.part holds30_42 0 254 (by decide +kernel))))

theorem holds29_33 : Block.ok 8 data29_33 :=
  Block.pass (b := (Block.add (Block.part data30_39 2108 1908) (Block.part data30_40 0 3180))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_39 2108 1908 (by decide +kernel)) (Block.ok.part holds30_40 0 3180 (by decide +kernel)))

theorem holds29_32 : Block.ok 8 data29_32 :=
  Block.pass (b := (Block.add (Block.part data30_38 1116 2900) (Block.part data30_39 0 2108))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_38 1116 2900 (by decide +kernel)) (Block.ok.part holds30_39 0 2108 (by decide +kernel)))

theorem holds29_31 : Block.ok 8 data29_31 :=
  Block.pass (b := (Block.add (Block.part data30_37 85 3931) (Block.part data30_38 0 1116))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_37 85 3931 (by decide +kernel)) (Block.ok.part holds30_38 0 1116 (by decide +kernel)))

theorem holds29_30 : Block.ok 8 data29_30 :=
  Block.pass (b := (Block.add (Block.part data30_35 3065 951) (Block.add data30_36 (Block.part data30_37 0 85)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_35 3065 951 (by decide +kernel)) (Block.ok.add holds30_36 (Block.ok.part holds30_37 0 85 (by decide +kernel))))

theorem holds29_29 : Block.ok 8 data29_29 :=
  Block.pass (b := (Block.add (Block.part data30_34 2098 1918) (Block.part data30_35 0 3065))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_34 2098 1918 (by decide +kernel)) (Block.ok.part holds30_35 0 3065 (by decide +kernel)))

theorem holds29_28 : Block.ok 8 data29_28 :=
  Block.pass (b := (Block.add (Block.part data30_33 1047 2969) (Block.part data30_34 0 2098))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_33 1047 2969 (by decide +kernel)) (Block.ok.part holds30_34 0 2098 (by decide +kernel)))

theorem holds29_27 : Block.ok 8 data29_27 :=
  Block.pass (b := (Block.add (Block.part data30_31 3961 55) (Block.add data30_32 (Block.part data30_33 0 1047)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_31 3961 55 (by decide +kernel)) (Block.ok.add holds30_32 (Block.ok.part holds30_33 0 1047 (by decide +kernel))))

theorem holds29_26 : Block.ok 8 data29_26 :=
  Block.pass (b := (Block.add (Block.part data30_30 2956 1060) (Block.part data30_31 0 3961))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_30 2956 1060 (by decide +kernel)) (Block.ok.part holds30_31 0 3961 (by decide +kernel)))

theorem holds29_25 : Block.ok 8 data29_25 :=
  Block.pass (b := (Block.add (Block.part data30_29 1942 2074) (Block.part data30_30 0 2956))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_29 1942 2074 (by decide +kernel)) (Block.ok.part holds30_30 0 2956 (by decide +kernel)))

theorem holds29_24 : Block.ok 8 data29_24 :=
  Block.pass (b := (Block.add (Block.part data30_28 976 3040) (Block.part data30_29 0 1942))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_28 976 3040 (by decide +kernel)) (Block.ok.part holds30_29 0 1942 (by decide +kernel)))

theorem holds29_23 : Block.ok 8 data29_23 :=
  Block.pass (b := (Block.add (Block.part data30_26 3926 90) (Block.add data30_27 (Block.part data30_28 0 976)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_26 3926 90 (by decide +kernel)) (Block.ok.add holds30_27 (Block.ok.part holds30_28 0 976 (by decide +kernel))))

theorem holds29_22 : Block.ok 8 data29_22 :=
  Block.pass (b := (Block.add (Block.part data30_25 2878 1137) (Block.part data30_26 0 3926))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_25 2878 1137 (by decide +kernel)) (Block.ok.part holds30_26 0 3926 (by decide +kernel)))

theorem holds29_21 : Block.ok 8 data29_21 :=
  Block.pass (b := (Block.add (Block.part data30_24 1928 2088) (Block.part data30_25 0 2878))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_24 1928 2088 (by decide +kernel)) (Block.ok.part holds30_25 0 2878 (by decide +kernel)))

theorem holds29_20 : Block.ok 8 data29_20 :=
  Block.pass (b := (Block.add (Block.part data30_23 997 3019) (Block.part data30_24 0 1928))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_23 997 3019 (by decide +kernel)) (Block.ok.part holds30_24 0 1928 (by decide +kernel)))

theorem holds29_19 : Block.ok 8 data29_19 :=
  Block.pass (b := (Block.add (Block.part data30_22 37 3979) (Block.part data30_23 0 997))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_22 37 3979 (by decide +kernel)) (Block.ok.part holds30_23 0 997 (by decide +kernel)))

theorem holds29_18 : Block.ok 8 data29_18 :=
  Block.pass (b := (Block.add (Block.part data30_20 3186 830) (Block.add data30_21 (Block.part data30_22 0 37)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_20 3186 830 (by decide +kernel)) (Block.ok.add holds30_21 (Block.ok.part holds30_22 0 37 (by decide +kernel))))

theorem holds29_17 : Block.ok 8 data29_17 :=
  Block.pass (b := (Block.add (Block.part data30_19 2296 1720) (Block.part data30_20 0 3186))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_19 2296 1720 (by decide +kernel)) (Block.ok.part holds30_20 0 3186 (by decide +kernel)))

theorem holds29_16 : Block.ok 8 data29_16 :=
  Block.pass (b := (Block.add (Block.part data30_18 1497 2519) (Block.part data30_19 0 2296))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_18 1497 2519 (by decide +kernel)) (Block.ok.part holds30_19 0 2296 (by decide +kernel)))

theorem holds29_15 : Block.ok 8 data29_15 :=
  Block.pass (b := (Block.add (Block.part data30_17 633 3383) (Block.part data30_18 0 1497))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_17 633 3383 (by decide +kernel)) (Block.ok.part holds30_18 0 1497 (by decide +kernel)))

theorem holds29_14 : Block.ok 8 data29_14 :=
  Block.pass (b := (Block.add (Block.part data30_15 3889 127) (Block.add data30_16 (Block.part data30_17 0 633)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_15 3889 127 (by decide +kernel)) (Block.ok.add holds30_16 (Block.ok.part holds30_17 0 633 (by decide +kernel))))

theorem holds29_13 : Block.ok 8 data29_13 :=
  Block.pass (b := (Block.add (Block.part data30_14 3129 887) (Block.part data30_15 0 3889))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_14 3129 887 (by decide +kernel)) (Block.ok.part holds30_15 0 3889 (by decide +kernel)))

theorem holds29_12 : Block.ok 8 data29_12 :=
  Block.pass (b := (Block.add (Block.part data30_13 2429 1587) (Block.part data30_14 0 3129))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_13 2429 1587 (by decide +kernel)) (Block.ok.part holds30_14 0 3129 (by decide +kernel)))

theorem holds29_11 : Block.ok 8 data29_11 :=
  Block.pass (b := (Block.add (Block.part data30_12 1575 2441) (Block.part data30_13 0 2429))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_12 1575 2441 (by decide +kernel)) (Block.ok.part holds30_13 0 2429 (by decide +kernel)))

theorem holds29_10 : Block.ok 8 data29_10 :=
  Block.pass (b := (Block.add (Block.part data30_11 826 3190) (Block.part data30_12 0 1575))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_11 826 3190 (by decide +kernel)) (Block.ok.part holds30_12 0 1575 (by decide +kernel)))

theorem holds29_9 : Block.ok 8 data29_9 :=
  Block.pass (b := (Block.add (Block.part data30_10 112 3904) (Block.part data30_11 0 826))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_10 112 3904 (by decide +kernel)) (Block.ok.part holds30_11 0 826 (by decide +kernel)))

theorem holds29_8 : Block.ok 8 data29_8 :=
  Block.pass (b := (Block.add (Block.part data30_8 3525 491) (Block.add data30_9 (Block.part data30_10 0 112)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_8 3525 491 (by decide +kernel)) (Block.ok.add holds30_9 (Block.ok.part holds30_10 0 112 (by decide +kernel))))

theorem holds29_7 : Block.ok 8 data29_7 :=
  Block.pass (b := (Block.add (Block.part data30_7 2956 1060) (Block.part data30_8 0 3525))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_7 2956 1060 (by decide +kernel)) (Block.ok.part holds30_8 0 3525 (by decide +kernel)))

theorem holds29_6 : Block.ok 8 data29_6 :=
  Block.pass (b := (Block.add (Block.part data30_6 2385 1631) (Block.part data30_7 0 2956))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_6 2385 1631 (by decide +kernel)) (Block.ok.part holds30_7 0 2956 (by decide +kernel)))

theorem holds29_5 : Block.ok 8 data29_5 :=
  Block.pass (b := (Block.add (Block.part data30_5 1841 2175) (Block.part data30_6 0 2385))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_5 1841 2175 (by decide +kernel)) (Block.ok.part holds30_6 0 2385 (by decide +kernel)))

theorem holds29_4 : Block.ok 8 data29_4 :=
  Block.pass (b := (Block.add (Block.part data30_4 1420 2596) (Block.part data30_5 0 1841))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_4 1420 2596 (by decide +kernel)) (Block.ok.part holds30_5 0 1841 (by decide +kernel)))

theorem holds29_3 : Block.ok 8 data29_3 :=
  Block.pass (b := (Block.add (Block.part data30_3 999 3017) (Block.part data30_4 0 1420))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_3 999 3017 (by decide +kernel)) (Block.ok.part holds30_4 0 1420 (by decide +kernel)))

theorem holds29_2 : Block.ok 8 data29_2 :=
  Block.pass (b := (Block.add (Block.part data30_2 654 3362) (Block.part data30_3 0 999))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_2 654 3362 (by decide +kernel)) (Block.ok.part holds30_3 0 999 (by decide +kernel)))

theorem holds29_1 : Block.ok 8 data29_1 :=
  Block.pass (b := (Block.add (Block.part data30_1 351 3665) (Block.part data30_2 0 654))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_1 351 3665 (by decide +kernel)) (Block.ok.part holds30_2 0 654 (by decide +kernel)))

theorem holds29_0 : Block.ok 8 data29_0 :=
  Block.pass (b := (Block.add data30_0 (Block.part data30_1 0 351))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds30_0 (Block.ok.part holds30_1 0 351 (by decide +kernel)))
