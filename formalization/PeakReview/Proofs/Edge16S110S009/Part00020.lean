module

public import PeakReview.Proofs.Edge16S110S009.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,488 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_16 1024 2866) (Block.part data9_17 0 342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 1024 2866 (by decide +kernel)) (Block.ok.part holds9_17 0 342 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_15 1664 2225) (Block.part data9_16 0 1024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 1664 2225 (by decide +kernel)) (Block.ok.part holds9_16 0 1024 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.add (Block.part data9_14 2194 1696) (Block.part data9_15 0 1664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 2194 1696 (by decide +kernel)) (Block.ok.part holds9_15 0 1664 (by decide +kernel)))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.add (Block.part data9_13 2810 1080) (Block.part data9_14 0 2194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 2810 1080 (by decide +kernel)) (Block.ok.part holds9_14 0 2194 (by decide +kernel)))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_12 3639 250) (Block.part data9_13 0 2810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 3639 250 (by decide +kernel)) (Block.ok.part holds9_13 0 2810 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.part data9_12 447 3192)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_12 447 3192 (by decide +kernel))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_11 1186 2704) (Block.part data9_12 0 447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 1186 2704 (by decide +kernel)) (Block.ok.part holds9_12 0 447 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_10 1968 1922) (Block.part data9_11 0 1186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 1968 1922 (by decide +kernel)) (Block.ok.part holds9_11 0 1186 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_9 2791 1098) (Block.part data9_10 0 1968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 2791 1098 (by decide +kernel)) (Block.ok.part holds9_10 0 1968 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_8 3668 222) (Block.part data9_9 0 2791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 3668 222 (by decide +kernel)) (Block.ok.part holds9_9 0 2791 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.part data9_8 744 2924)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 744 2924 (by decide +kernel))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_7 1648 2242) (Block.part data9_8 0 744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 1648 2242 (by decide +kernel)) (Block.ok.part holds9_8 0 744 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_6 2588 1301) (Block.part data9_7 0 1648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 2588 1301 (by decide +kernel)) (Block.ok.part holds9_7 0 1648 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_5 3472 418) (Block.part data9_6 0 2588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 3472 418 (by decide +kernel)) (Block.ok.part holds9_6 0 2588 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.part data9_5 538 2934)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_5 538 2934 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_4 1610 2280) (Block.part data9_5 0 538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 1610 2280 (by decide +kernel)) (Block.ok.part holds9_5 0 538 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 2488 1401) (Block.part data9_4 0 1610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2488 1401 (by decide +kernel)) (Block.ok.part holds9_4 0 1610 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 3310 580) (Block.part data9_3 0 2488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 3310 580 (by decide +kernel)) (Block.ok.part holds9_3 0 2488 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_2 290 3020)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 290 3020 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 1457 2433) (Block.part data9_2 0 290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1457 2433 (by decide +kernel)) (Block.ok.part holds9_2 0 290 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2663 1226) (Block.part data9_1 0 1457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2663 1226 (by decide +kernel)) (Block.ok.part holds9_1 0 1457 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2663)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2663 (by decide +kernel))

theorem holds7_38 : Block.ok 16 data7_38 :=
  Block.pass (b := (Block.part data8_35 236 3756)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_35 236 3756 (by decide +kernel))

theorem holds7_37 : Block.ok 16 data7_37 :=
  Block.pass (b := (Block.add (Block.part data8_34 562 3430) (Block.part data8_35 0 236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_34 562 3430 (by decide +kernel)) (Block.ok.part holds8_35 0 236 (by decide +kernel)))

theorem holds7_36 : Block.ok 16 data7_36 :=
  Block.pass (b := (Block.add (Block.part data8_33 904 3088) (Block.part data8_34 0 562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_33 904 3088 (by decide +kernel)) (Block.ok.part holds8_34 0 562 (by decide +kernel)))

theorem holds7_35 : Block.ok 16 data7_35 :=
  Block.pass (b := (Block.add (Block.part data8_32 1297 2694) (Block.part data8_33 0 904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_32 1297 2694 (by decide +kernel)) (Block.ok.part holds8_33 0 904 (by decide +kernel)))

theorem holds7_34 : Block.ok 16 data7_34 :=
  Block.pass (b := (Block.add (Block.part data8_31 1497 2495) (Block.part data8_32 0 1297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_31 1497 2495 (by decide +kernel)) (Block.ok.part holds8_32 0 1297 (by decide +kernel)))

theorem holds7_33 : Block.ok 16 data7_33 :=
  Block.pass (b := (Block.add (Block.part data8_30 1793 2199) (Block.part data8_31 0 1497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_30 1793 2199 (by decide +kernel)) (Block.ok.part holds8_31 0 1497 (by decide +kernel)))

theorem holds7_32 : Block.ok 16 data7_32 :=
  Block.pass (b := (Block.add (Block.part data8_29 2121 1871) (Block.part data8_30 0 1793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_29 2121 1871 (by decide +kernel)) (Block.ok.part holds8_30 0 1793 (by decide +kernel)))

theorem holds7_31 : Block.ok 16 data7_31 :=
  Block.pass (b := (Block.add (Block.part data8_28 2482 1509) (Block.part data8_29 0 2121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_28 2482 1509 (by decide +kernel)) (Block.ok.part holds8_29 0 2121 (by decide +kernel)))

theorem holds7_30 : Block.ok 16 data7_30 :=
  Block.pass (b := (Block.add (Block.part data8_27 2862 1130) (Block.part data8_28 0 2482))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_27 2862 1130 (by decide +kernel)) (Block.ok.part holds8_28 0 2482 (by decide +kernel)))

theorem holds7_29 : Block.ok 16 data7_29 :=
  Block.pass (b := (Block.add (Block.part data8_26 3174 818) (Block.part data8_27 0 2862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_26 3174 818 (by decide +kernel)) (Block.ok.part holds8_27 0 2862 (by decide +kernel)))

theorem holds7_28 : Block.ok 16 data7_28 :=
  Block.pass (b := (Block.add (Block.part data8_25 3527 464) (Block.part data8_26 0 3174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_25 3527 464 (by decide +kernel)) (Block.ok.part holds8_26 0 3174 (by decide +kernel)))

theorem holds7_27 : Block.ok 16 data7_27 :=
  Block.pass (b := (Block.add (Block.part data8_24 3916 76) (Block.part data8_25 0 3527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_24 3916 76 (by decide +kernel)) (Block.ok.part holds8_25 0 3527 (by decide +kernel)))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.part data8_24 285 3631)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_24 285 3631 (by decide +kernel))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_23 601 3391) (Block.part data8_24 0 285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 601 3391 (by decide +kernel)) (Block.ok.part holds8_24 0 285 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_22 871 3121) (Block.part data8_23 0 601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 871 3121 (by decide +kernel)) (Block.ok.part holds8_23 0 601 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_21 1195 2796) (Block.part data8_22 0 871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 1195 2796 (by decide +kernel)) (Block.ok.part holds8_22 0 871 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_20 1469 2523) (Block.part data8_21 0 1195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 1469 2523 (by decide +kernel)) (Block.ok.part holds8_21 0 1195 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_19 1627 2365) (Block.part data8_20 0 1469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 1627 2365 (by decide +kernel)) (Block.ok.part holds8_20 0 1469 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_18 1878 2113) (Block.part data8_19 0 1627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 1878 2113 (by decide +kernel)) (Block.ok.part holds8_19 0 1627 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_17 2171 1821) (Block.part data8_18 0 1878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 2171 1821 (by decide +kernel)) (Block.ok.part holds8_18 0 1878 (by decide +kernel)))
