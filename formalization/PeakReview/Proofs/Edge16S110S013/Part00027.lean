module

public import PeakReview.Proofs.Edge16S110S013.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,884 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3907 118) (Block.part data8_1 0 3672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3907 118 (by decide +kernel)) (Block.ok.part holds8_1 0 3672 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3907)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3907 (by decide +kernel))

theorem holds6_32 : Block.ok 16 data6_32 :=
  Block.pass (b := (Block.add (Block.part data7_38 3113 831) data7_39)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_38 3113 831 (by decide +kernel)) holds7_39)

theorem holds6_31 : Block.ok 16 data6_31 :=
  Block.pass (b := (Block.add (Block.part data7_37 2438 1507) (Block.part data7_38 0 3113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_37 2438 1507 (by decide +kernel)) (Block.ok.part holds7_38 0 3113 (by decide +kernel)))

theorem holds6_30 : Block.ok 16 data6_30 :=
  Block.pass (b := (Block.add (Block.part data7_36 1555 2389) (Block.part data7_37 0 2438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_36 1555 2389 (by decide +kernel)) (Block.ok.part holds7_37 0 2438 (by decide +kernel)))

theorem holds6_29 : Block.ok 16 data6_29 :=
  Block.pass (b := (Block.add (Block.part data7_35 616 3329) (Block.part data7_36 0 1555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_35 616 3329 (by decide +kernel)) (Block.ok.part holds7_36 0 1555 (by decide +kernel)))

theorem holds6_28 : Block.ok 16 data6_28 :=
  Block.pass (b := (Block.add (Block.part data7_33 3510 435) (Block.add data7_34 (Block.part data7_35 0 616)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_33 3510 435 (by decide +kernel)) (Block.ok.add holds7_34 (Block.ok.part holds7_35 0 616 (by decide +kernel))))

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.add (Block.part data7_32 2621 1323) (Block.part data7_33 0 3510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_32 2621 1323 (by decide +kernel)) (Block.ok.part holds7_33 0 3510 (by decide +kernel)))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_31 1751 2194) (Block.part data7_32 0 2621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_31 1751 2194 (by decide +kernel)) (Block.ok.part holds7_32 0 2621 (by decide +kernel)))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_30 784 3160) (Block.part data7_31 0 1751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_30 784 3160 (by decide +kernel)) (Block.ok.part holds7_31 0 1751 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_29 204 3741) (Block.part data7_30 0 784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_29 204 3741 (by decide +kernel)) (Block.ok.part holds7_30 0 784 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_27 3467 478) (Block.add data7_28 (Block.part data7_29 0 204)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_27 3467 478 (by decide +kernel)) (Block.ok.add holds7_28 (Block.ok.part holds7_29 0 204 (by decide +kernel))))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_26 2820 1124) (Block.part data7_27 0 3467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_26 2820 1124 (by decide +kernel)) (Block.ok.part holds7_27 0 3467 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_25 2031 1914) (Block.part data7_26 0 2820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 2031 1914 (by decide +kernel)) (Block.ok.part holds7_26 0 2820 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_24 1242 2702) (Block.part data7_25 0 2031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 1242 2702 (by decide +kernel)) (Block.ok.part holds7_25 0 2031 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_23 521 3424) (Block.part data7_24 0 1242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 521 3424 (by decide +kernel)) (Block.ok.part holds7_24 0 1242 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_21 3638 307) (Block.add data7_22 (Block.part data7_23 0 521)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 3638 307 (by decide +kernel)) (Block.ok.add holds7_22 (Block.ok.part holds7_23 0 521 (by decide +kernel))))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_20 2867 1077) (Block.part data7_21 0 3638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 2867 1077 (by decide +kernel)) (Block.ok.part holds7_21 0 3638 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_19 2004 1941) (Block.part data7_20 0 2867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 2004 1941 (by decide +kernel)) (Block.ok.part holds7_20 0 2867 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_18 985 2959) (Block.part data7_19 0 2004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 985 2959 (by decide +kernel)) (Block.ok.part holds7_19 0 2004 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_17 44 3901) (Block.part data7_18 0 985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 44 3901 (by decide +kernel)) (Block.ok.part holds7_18 0 985 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_15 3001 944) (Block.add data7_16 (Block.part data7_17 0 44)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 3001 944 (by decide +kernel)) (Block.ok.add holds7_16 (Block.ok.part holds7_17 0 44 (by decide +kernel))))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_14 2152 1792) (Block.part data7_15 0 3001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 2152 1792 (by decide +kernel)) (Block.ok.part holds7_15 0 3001 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_13 1239 2706) (Block.part data7_14 0 2152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 1239 2706 (by decide +kernel)) (Block.ok.part holds7_14 0 2152 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_12 356 3588) (Block.part data7_13 0 1239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 356 3588 (by decide +kernel)) (Block.ok.part holds7_13 0 1239 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_10 3348 596) (Block.add data7_11 (Block.part data7_12 0 356)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 3348 596 (by decide +kernel)) (Block.ok.add holds7_11 (Block.ok.part holds7_12 0 356 (by decide +kernel))))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_9 2467 1478) (Block.part data7_10 0 3348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 2467 1478 (by decide +kernel)) (Block.ok.part holds7_10 0 3348 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_8 1647 2297) (Block.part data7_9 0 2467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 1647 2297 (by decide +kernel)) (Block.ok.part holds7_9 0 2467 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_7 844 3101) (Block.part data7_8 0 1647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 844 3101 (by decide +kernel)) (Block.ok.part holds7_8 0 1647 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_6 24 3920) (Block.part data7_7 0 844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 24 3920 (by decide +kernel)) (Block.ok.part holds7_7 0 844 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 3143 801) (Block.add data7_5 (Block.part data7_6 0 24)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3143 801 (by decide +kernel)) (Block.ok.add holds7_5 (Block.ok.part holds7_6 0 24 (by decide +kernel))))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 2364 1581) (Block.part data7_4 0 3143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 2364 1581 (by decide +kernel)) (Block.ok.part holds7_4 0 3143 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 1614 2330) (Block.part data7_3 0 2364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1614 2330 (by decide +kernel)) (Block.ok.part holds7_3 0 2364 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 803 3142) (Block.part data7_2 0 1614))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 803 3142 (by decide +kernel)) (Block.ok.part holds7_2 0 1614 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 803 (by decide +kernel)))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_31 2771 1229) data6_32)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_31 2771 1229 (by decide +kernel)) holds6_32)

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_30 1564 2436) (Block.part data6_31 0 2771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_30 1564 2436 (by decide +kernel)) (Block.ok.part holds6_31 0 2771 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_29 240 3760) (Block.part data6_30 0 1564))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_29 240 3760 (by decide +kernel)) (Block.ok.part holds6_30 0 1564 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_27 2811 1189) (Block.add data6_28 (Block.part data6_29 0 240)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_27 2811 1189 (by decide +kernel)) (Block.ok.add holds6_28 (Block.ok.part holds6_29 0 240 (by decide +kernel))))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_26 1480 2520) (Block.part data6_27 0 2811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_26 1480 2520 (by decide +kernel)) (Block.ok.part holds6_27 0 2811 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_25 180 3820) (Block.part data6_26 0 1480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 180 3820 (by decide +kernel)) (Block.ok.part holds6_26 0 1480 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_23 2896 1104) (Block.add data6_24 (Block.part data6_25 0 180)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 2896 1104 (by decide +kernel)) (Block.ok.add holds6_24 (Block.ok.part holds6_25 0 180 (by decide +kernel))))
