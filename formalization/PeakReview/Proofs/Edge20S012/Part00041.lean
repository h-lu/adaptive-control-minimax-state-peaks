module

public import PeakReview.Proofs.Edge20S012.Part00034

/-! Terminal root 20. The kernel checks every transition on 166,558 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 738 3231) (Block.part data17_6 0 745))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 738 3231 (by decide +kernel)) (Block.ok.part holds17_6 0 745 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 711 3257) (Block.part data17_5 0 738))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 711 3257 (by decide +kernel)) (Block.ok.part holds17_5 0 738 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 548 3420) (Block.part data17_4 0 711))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 548 3420 (by decide +kernel)) (Block.ok.part holds17_4 0 711 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 335 3634) (Block.part data17_3 0 548))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 335 3634 (by decide +kernel)) (Block.ok.part holds17_3 0 548 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 31 3937) (Block.part data17_2 0 335))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 31 3937 (by decide +kernel)) (Block.ok.part holds17_2 0 335 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 31))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 31 (by decide +kernel)))

theorem holds15_34 : Block.ok 20 data15_34 :=
  Block.pass (b := (Block.add (Block.part data16_38 2822 1183) data16_39)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_38 2822 1183 (by decide +kernel)) holds16_39)

theorem holds15_33 : Block.ok 20 data15_33 :=
  Block.pass (b := (Block.add (Block.part data16_37 1978 2026) (Block.part data16_38 0 2822))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_37 1978 2026 (by decide +kernel)) (Block.ok.part holds16_38 0 2822 (by decide +kernel)))

theorem holds15_32 : Block.ok 20 data15_32 :=
  Block.pass (b := (Block.add (Block.part data16_36 1122 2883) (Block.part data16_37 0 1978))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_36 1122 2883 (by decide +kernel)) (Block.ok.part holds16_37 0 1978 (by decide +kernel)))

theorem holds15_31 : Block.ok 20 data15_31 :=
  Block.pass (b := (Block.add (Block.part data16_35 315 3690) (Block.part data16_36 0 1122))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_35 315 3690 (by decide +kernel)) (Block.ok.part holds16_36 0 1122 (by decide +kernel)))

theorem holds15_30 : Block.ok 20 data15_30 :=
  Block.pass (b := (Block.add (Block.part data16_33 3584 421) (Block.add data16_34 (Block.part data16_35 0 315)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_33 3584 421 (by decide +kernel)) (Block.ok.add holds16_34 (Block.ok.part holds16_35 0 315 (by decide +kernel))))

theorem holds15_29 : Block.ok 20 data15_29 :=
  Block.pass (b := (Block.add (Block.part data16_32 2956 1048) (Block.part data16_33 0 3584))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_32 2956 1048 (by decide +kernel)) (Block.ok.part holds16_33 0 3584 (by decide +kernel)))

theorem holds15_28 : Block.ok 20 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_31 2314 1691) (Block.part data16_32 0 2956))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_31 2314 1691 (by decide +kernel)) (Block.ok.part holds16_32 0 2956 (by decide +kernel)))

theorem holds15_27 : Block.ok 20 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_30 1792 2213) (Block.part data16_31 0 2314))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_30 1792 2213 (by decide +kernel)) (Block.ok.part holds16_31 0 2314 (by decide +kernel)))

theorem holds15_26 : Block.ok 20 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_29 905 3099) (Block.part data16_30 0 1792))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 905 3099 (by decide +kernel)) (Block.ok.part holds16_30 0 1792 (by decide +kernel)))

theorem holds15_25 : Block.ok 20 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_28 54 3951) (Block.part data16_29 0 905))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 54 3951 (by decide +kernel)) (Block.ok.part holds16_29 0 905 (by decide +kernel)))

theorem holds15_24 : Block.ok 20 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_26 3345 659) (Block.add data16_27 (Block.part data16_28 0 54)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 3345 659 (by decide +kernel)) (Block.ok.add holds16_27 (Block.ok.part holds16_28 0 54 (by decide +kernel))))

theorem holds15_23 : Block.ok 20 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_25 2735 1270) (Block.part data16_26 0 3345))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 2735 1270 (by decide +kernel)) (Block.ok.part holds16_26 0 3345 (by decide +kernel)))

theorem holds15_22 : Block.ok 20 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_24 2169 1835) (Block.part data16_25 0 2735))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 2169 1835 (by decide +kernel)) (Block.ok.part holds16_25 0 2735 (by decide +kernel)))

theorem holds15_21 : Block.ok 20 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_23 1726 2279) (Block.part data16_24 0 2169))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 1726 2279 (by decide +kernel)) (Block.ok.part holds16_24 0 2169 (by decide +kernel)))

theorem holds15_20 : Block.ok 20 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_22 1404 2601) (Block.part data16_23 0 1726))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 1404 2601 (by decide +kernel)) (Block.ok.part holds16_23 0 1726 (by decide +kernel)))

theorem holds15_19 : Block.ok 20 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_21 959 3045) (Block.part data16_22 0 1404))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 959 3045 (by decide +kernel)) (Block.ok.part holds16_22 0 1404 (by decide +kernel)))

theorem holds15_18 : Block.ok 20 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_20 468 3537) (Block.part data16_21 0 959))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 468 3537 (by decide +kernel)) (Block.ok.part holds16_21 0 959 (by decide +kernel)))

theorem holds15_17 : Block.ok 20 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_19 5 4000) (Block.part data16_20 0 468))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 5 4000 (by decide +kernel)) (Block.ok.part holds16_20 0 468 (by decide +kernel)))

theorem holds15_16 : Block.ok 20 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_17 3595 410) (Block.add data16_18 (Block.part data16_19 0 5)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 3595 410 (by decide +kernel)) (Block.ok.add holds16_18 (Block.ok.part holds16_19 0 5 (by decide +kernel))))

theorem holds15_15 : Block.ok 20 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_16 2996 1008) (Block.part data16_17 0 3595))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 2996 1008 (by decide +kernel)) (Block.ok.part holds16_17 0 3595 (by decide +kernel)))

theorem holds15_14 : Block.ok 20 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_15 2511 1494) (Block.part data16_16 0 2996))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 2511 1494 (by decide +kernel)) (Block.ok.part holds16_16 0 2996 (by decide +kernel)))

theorem holds15_13 : Block.ok 20 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_14 1913 2092) (Block.part data16_15 0 2511))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 1913 2092 (by decide +kernel)) (Block.ok.part holds16_15 0 2511 (by decide +kernel)))

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_13 1305 2699) (Block.part data16_14 0 1913))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 1305 2699 (by decide +kernel)) (Block.ok.part holds16_14 0 1913 (by decide +kernel)))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_12 887 3118) (Block.part data16_13 0 1305))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 887 3118 (by decide +kernel)) (Block.ok.part holds16_13 0 1305 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_11 407 3598) (Block.part data16_12 0 887))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 407 3598 (by decide +kernel)) (Block.ok.part holds16_12 0 887 (by decide +kernel)))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_9 3971 34) (Block.add data16_10 (Block.part data16_11 0 407)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 3971 34 (by decide +kernel)) (Block.ok.add holds16_10 (Block.ok.part holds16_11 0 407 (by decide +kernel))))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_8 3427 577) (Block.part data16_9 0 3971))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 3427 577 (by decide +kernel)) (Block.ok.part holds16_9 0 3971 (by decide +kernel)))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_7 3012 993) (Block.part data16_8 0 3427))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 3012 993 (by decide +kernel)) (Block.ok.part holds16_8 0 3427 (by decide +kernel)))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_6 2522 1483) (Block.part data16_7 0 3012))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2522 1483 (by decide +kernel)) (Block.ok.part holds16_7 0 3012 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 2101 1903) (Block.part data16_6 0 2522))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 2101 1903 (by decide +kernel)) (Block.ok.part holds16_6 0 2522 (by decide +kernel)))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 1751 2254) (Block.part data16_5 0 2101))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1751 2254 (by decide +kernel)) (Block.ok.part holds16_5 0 2101 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 1468 2537) (Block.part data16_4 0 1751))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 1468 2537 (by decide +kernel)) (Block.ok.part holds16_4 0 1751 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 1061 2943) (Block.part data16_3 0 1468))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 1061 2943 (by decide +kernel)) (Block.ok.part holds16_3 0 1468 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 574 3431) (Block.part data16_2 0 1061))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 574 3431 (by decide +kernel)) (Block.ok.part holds16_2 0 1061 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 574))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 574 (by decide +kernel)))

theorem holds14_27 : Block.ok 20 data14_27 :=
  Block.pass (b := (Block.add (Block.part data15_33 2500 1459) data15_34)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_33 2500 1459 (by decide +kernel)) holds15_34)
