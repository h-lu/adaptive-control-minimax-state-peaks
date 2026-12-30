module

public import PeakReview.Proofs.Edge16S104.Part00069

/-! Terminal root 16. The kernel checks every transition on 167,471 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_15 2649 1317) (Block.add data16_16 (Block.part data16_17 0 334)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 2649 1317 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 334 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_14 980 2987) (Block.part data16_15 0 2649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 980 2987 (by decide +kernel)) (Block.ok.part holds16_15 0 2649 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 3343 623) (Block.add data16_13 (Block.part data16_14 0 980)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 3343 623 (by decide +kernel)) (Block.ok.add holds16_13 (Block.ok.part holds16_14 0 980 (by decide +kernel))))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 1644 2323) (Block.part data16_12 0 3343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1644 2323 (by decide +kernel)) (Block.ok.part holds16_12 0 3343 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 3937 29) (Block.add data16_10 (Block.part data16_11 0 1644)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 3937 29 (by decide +kernel)) (Block.ok.add holds16_10 (Block.ok.part holds16_11 0 1644 (by decide +kernel))))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 2224 1743) (Block.part data16_9 0 3937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 2224 1743 (by decide +kernel)) (Block.ok.part holds16_9 0 3937 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_7 582 3385) (Block.part data16_8 0 2224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 582 3385 (by decide +kernel)) (Block.ok.part holds16_8 0 2224 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 2865 1102) (Block.add data16_6 (Block.part data16_7 0 582)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 2865 1102 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 582 (by decide +kernel))))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 1168 2799) (Block.part data16_5 0 2865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1168 2799 (by decide +kernel)) (Block.ok.part holds16_5 0 2865 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 3456 511) (Block.add data16_3 (Block.part data16_4 0 1168)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3456 511 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 1168 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1671 2296) (Block.part data16_2 0 3456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1671 2296 (by decide +kernel)) (Block.ok.part holds16_2 0 3456 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1671 (by decide +kernel)))

theorem holds14_24 : Block.ok 16 data14_24 :=
  Block.pass (b := (Block.add (Block.part data15_35 2241 1738) data15_36)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_35 2241 1738 (by decide +kernel)) holds15_36)

theorem holds14_23 : Block.ok 16 data14_23 :=
  Block.pass (b := (Block.add (Block.part data15_34 401 3578) (Block.part data15_35 0 2241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_34 401 3578 (by decide +kernel)) (Block.ok.part holds15_35 0 2241 (by decide +kernel)))

theorem holds14_22 : Block.ok 16 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_32 2660 1319) (Block.add data15_33 (Block.part data15_34 0 401)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_32 2660 1319 (by decide +kernel)) (Block.ok.add holds15_33 (Block.ok.part holds15_34 0 401 (by decide +kernel))))

theorem holds14_21 : Block.ok 16 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_31 819 3160) (Block.part data15_32 0 2660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_31 819 3160 (by decide +kernel)) (Block.ok.part holds15_32 0 2660 (by decide +kernel)))

theorem holds14_20 : Block.ok 16 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_29 2913 1066) (Block.add data15_30 (Block.part data15_31 0 819)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_29 2913 1066 (by decide +kernel)) (Block.ok.add holds15_30 (Block.ok.part holds15_31 0 819 (by decide +kernel))))

theorem holds14_19 : Block.ok 16 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_28 1049 2930) (Block.part data15_29 0 2913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_28 1049 2930 (by decide +kernel)) (Block.ok.part holds15_29 0 2913 (by decide +kernel)))

theorem holds14_18 : Block.ok 16 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_26 2999 980) (Block.add data15_27 (Block.part data15_28 0 1049)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_26 2999 980 (by decide +kernel)) (Block.ok.add holds15_27 (Block.ok.part holds15_28 0 1049 (by decide +kernel))))

theorem holds14_17 : Block.ok 16 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_25 1086 2893) (Block.part data15_26 0 2999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 1086 2893 (by decide +kernel)) (Block.ok.part holds15_26 0 2999 (by decide +kernel)))

theorem holds14_16 : Block.ok 16 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_23 3043 936) (Block.add data15_24 (Block.part data15_25 0 1086)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 3043 936 (by decide +kernel)) (Block.ok.add holds15_24 (Block.ok.part holds15_25 0 1086 (by decide +kernel))))

theorem holds14_15 : Block.ok 16 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_22 972 3007) (Block.part data15_23 0 3043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 972 3007 (by decide +kernel)) (Block.ok.part holds15_23 0 3043 (by decide +kernel)))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_20 2872 1107) (Block.add data15_21 (Block.part data15_22 0 972)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 2872 1107 (by decide +kernel)) (Block.ok.add holds15_21 (Block.ok.part holds15_22 0 972 (by decide +kernel))))

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_19 755 3224) (Block.part data15_20 0 2872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 755 3224 (by decide +kernel)) (Block.ok.part holds15_20 0 2872 (by decide +kernel)))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_17 2507 1472) (Block.add data15_18 (Block.part data15_19 0 755)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 2507 1472 (by decide +kernel)) (Block.ok.add holds15_18 (Block.ok.part holds15_19 0 755 (by decide +kernel))))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_16 387 3592) (Block.part data15_17 0 2507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 387 3592 (by decide +kernel)) (Block.ok.part holds15_17 0 2507 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_14 2311 1668) (Block.add data15_15 (Block.part data15_16 0 387)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 2311 1668 (by decide +kernel)) (Block.ok.add holds15_15 (Block.ok.part holds15_16 0 387 (by decide +kernel))))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_13 214 3765) (Block.part data15_14 0 2311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 214 3765 (by decide +kernel)) (Block.ok.part holds15_14 0 2311 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_11 2318 1661) (Block.add data15_12 (Block.part data15_13 0 214)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 2318 1661 (by decide +kernel)) (Block.ok.add holds15_12 (Block.ok.part holds15_13 0 214 (by decide +kernel))))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_10 501 3478) (Block.part data15_11 0 2318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 501 3478 (by decide +kernel)) (Block.ok.part holds15_11 0 2318 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 2718 1261) (Block.add data15_9 (Block.part data15_10 0 501)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 2718 1261 (by decide +kernel)) (Block.ok.add holds15_9 (Block.ok.part holds15_10 0 501 (by decide +kernel))))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_7 901 3078) (Block.part data15_8 0 2718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 901 3078 (by decide +kernel)) (Block.ok.part holds15_8 0 2718 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 3077 902) (Block.add data15_6 (Block.part data15_7 0 901)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 3077 902 (by decide +kernel)) (Block.ok.add holds15_6 (Block.ok.part holds15_7 0 901 (by decide +kernel))))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 1335 2644) (Block.part data15_5 0 3077))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 1335 2644 (by decide +kernel)) (Block.ok.part holds15_5 0 3077 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 3400 579) (Block.add data15_3 (Block.part data15_4 0 1335)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 3400 579 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 1335 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1691 2288) (Block.part data15_2 0 3400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1691 2288 (by decide +kernel)) (Block.ok.part holds15_2 0 3400 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1691 (by decide +kernel)))

theorem holds13_17 : Block.ok 16 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_23 2714 1279) data14_24)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_23 2714 1279 (by decide +kernel)) holds14_24)

theorem holds13_16 : Block.ok 16 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_22 1396 2596) (Block.part data14_23 0 2714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_22 1396 2596 (by decide +kernel)) (Block.ok.part holds14_23 0 2714 (by decide +kernel)))

theorem holds13_15 : Block.ok 16 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_20 3813 179) (Block.add data14_21 (Block.part data14_22 0 1396)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 3813 179 (by decide +kernel)) (Block.ok.add holds14_21 (Block.ok.part holds14_22 0 1396 (by decide +kernel))))

theorem holds13_14 : Block.ok 16 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_19 2307 1686) (Block.part data14_20 0 3813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 2307 1686 (by decide +kernel)) (Block.ok.part holds14_20 0 3813 (by decide +kernel)))

theorem holds13_13 : Block.ok 16 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_18 832 3161) (Block.part data14_19 0 2307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 832 3161 (by decide +kernel)) (Block.ok.part holds14_19 0 2307 (by decide +kernel)))
