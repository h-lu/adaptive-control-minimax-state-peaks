module

public import PeakReview.Proofs.Edge20S001.Part00027

/-! Terminal root 20. The kernel checks every transition on 167,418 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3260 672) (Block.part data17_1 0 2747))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3260 672 (by decide +kernel)) (Block.ok.part holds17_1 0 2747 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3260)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3260 (by decide +kernel))

theorem holds15_27 : Block.ok 20 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_29 2821 1096) data16_30)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 2821 1096 (by decide +kernel)) holds16_30)

theorem holds15_26 : Block.ok 20 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_28 1771 2146) (Block.part data16_29 0 2821))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 1771 2146 (by decide +kernel)) (Block.ok.part holds16_29 0 2821 (by decide +kernel)))

theorem holds15_25 : Block.ok 20 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_27 940 2978) (Block.part data16_28 0 1771))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 940 2978 (by decide +kernel)) (Block.ok.part holds16_28 0 1771 (by decide +kernel)))

theorem holds15_24 : Block.ok 20 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_26 166 3751) (Block.part data16_27 0 940))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 166 3751 (by decide +kernel)) (Block.ok.part holds16_27 0 940 (by decide +kernel)))

theorem holds15_23 : Block.ok 20 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_24 3264 654) (Block.add data16_25 (Block.part data16_26 0 166)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 3264 654 (by decide +kernel)) (Block.ok.add holds16_25 (Block.ok.part holds16_26 0 166 (by decide +kernel))))

theorem holds15_22 : Block.ok 20 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_23 2632 1285) (Block.part data16_24 0 3264))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 2632 1285 (by decide +kernel)) (Block.ok.part holds16_24 0 3264 (by decide +kernel)))

theorem holds15_21 : Block.ok 20 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_22 2123 1794) (Block.part data16_23 0 2632))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 2123 1794 (by decide +kernel)) (Block.ok.part holds16_23 0 2632 (by decide +kernel)))

theorem holds15_20 : Block.ok 20 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_21 1724 2194) (Block.part data16_22 0 2123))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 1724 2194 (by decide +kernel)) (Block.ok.part holds16_22 0 2123 (by decide +kernel)))

theorem holds15_19 : Block.ok 20 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_20 1214 2703) (Block.part data16_21 0 1724))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 1214 2703 (by decide +kernel)) (Block.ok.part holds16_21 0 1724 (by decide +kernel)))

theorem holds15_18 : Block.ok 20 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_19 783 3134) (Block.part data16_20 0 1214))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 783 3134 (by decide +kernel)) (Block.ok.part holds16_20 0 1214 (by decide +kernel)))

theorem holds15_17 : Block.ok 20 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_18 592 3326) (Block.part data16_19 0 783))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 592 3326 (by decide +kernel)) (Block.ok.part holds16_19 0 783 (by decide +kernel)))

theorem holds15_16 : Block.ok 20 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_17 296 3621) (Block.part data16_18 0 592))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 296 3621 (by decide +kernel)) (Block.ok.part holds16_18 0 592 (by decide +kernel)))

theorem holds15_15 : Block.ok 20 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_15 3883 35) (Block.add data16_16 (Block.part data16_17 0 296)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3883 35 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 296 (by decide +kernel))))

theorem holds15_14 : Block.ok 20 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_14 3397 520) (Block.part data16_15 0 3883))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 3397 520 (by decide +kernel)) (Block.ok.part holds16_15 0 3883 (by decide +kernel)))

theorem holds15_13 : Block.ok 20 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_13 2945 972) (Block.part data16_14 0 3397))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 2945 972 (by decide +kernel)) (Block.ok.part holds16_14 0 3397 (by decide +kernel)))

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_12 2586 1332) (Block.part data16_13 0 2945))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 2586 1332 (by decide +kernel)) (Block.ok.part holds16_13 0 2945 (by decide +kernel)))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_11 2268 1649) (Block.part data16_12 0 2586))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 2268 1649 (by decide +kernel)) (Block.ok.part holds16_12 0 2586 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_10 2014 1903) (Block.part data16_11 0 2268))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 2014 1903 (by decide +kernel)) (Block.ok.part holds16_11 0 2268 (by decide +kernel)))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_9 1701 2217) (Block.part data16_10 0 2014))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 1701 2217 (by decide +kernel)) (Block.ok.part holds16_10 0 2014 (by decide +kernel)))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_8 1488 2429) (Block.part data16_9 0 1701))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 1488 2429 (by decide +kernel)) (Block.ok.part holds16_9 0 1701 (by decide +kernel)))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_7 1361 2556) (Block.part data16_8 0 1488))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 1361 2556 (by decide +kernel)) (Block.ok.part holds16_8 0 1488 (by decide +kernel)))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_6 864 3054) (Block.part data16_7 0 1361))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 864 3054 (by decide +kernel)) (Block.ok.part holds16_7 0 1361 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 492 3425) (Block.part data16_6 0 864))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 492 3425 (by decide +kernel)) (Block.ok.part holds16_6 0 864 (by decide +kernel)))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 149 3768) (Block.part data16_5 0 492))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 149 3768 (by decide +kernel)) (Block.ok.part holds16_5 0 492 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_2 3893 24) (Block.add data16_3 (Block.part data16_4 0 149)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3893 24 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 149 (by decide +kernel))))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_1 3731 186) (Block.part data16_2 0 3893))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 3731 186 (by decide +kernel)) (Block.ok.part holds16_2 0 3893 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_0 3865 52) (Block.part data16_1 0 3731))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_0 3865 52 (by decide +kernel)) (Block.ok.part holds16_1 0 3731 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.part data16_0 0 3865)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 0 3865 (by decide +kernel))

theorem holds14_23 : Block.ok 20 data14_23 :=
  Block.pass (b := (Block.add (Block.part data15_26 2904 1086) data15_27)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_26 2904 1086 (by decide +kernel)) holds15_27)

theorem holds14_22 : Block.ok 20 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_25 1966 2023) (Block.part data15_26 0 2904))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 1966 2023 (by decide +kernel)) (Block.ok.part holds15_26 0 2904 (by decide +kernel)))

theorem holds14_21 : Block.ok 20 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_24 1038 2952) (Block.part data15_25 0 1966))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 1038 2952 (by decide +kernel)) (Block.ok.part holds15_25 0 1966 (by decide +kernel)))

theorem holds14_20 : Block.ok 20 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_23 223 3767) (Block.part data15_24 0 1038))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 223 3767 (by decide +kernel)) (Block.ok.part holds15_24 0 1038 (by decide +kernel)))

theorem holds14_19 : Block.ok 20 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_21 3355 635) (Block.add data15_22 (Block.part data15_23 0 223)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 3355 635 (by decide +kernel)) (Block.ok.add holds15_22 (Block.ok.part holds15_23 0 223 (by decide +kernel))))

theorem holds14_18 : Block.ok 20 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_20 2615 1374) (Block.part data15_21 0 3355))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 2615 1374 (by decide +kernel)) (Block.ok.part holds15_21 0 3355 (by decide +kernel)))

theorem holds14_17 : Block.ok 20 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_19 1853 2137) (Block.part data15_20 0 2615))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 1853 2137 (by decide +kernel)) (Block.ok.part holds15_20 0 2615 (by decide +kernel)))

theorem holds14_16 : Block.ok 20 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_18 1294 2696) (Block.part data15_19 0 1853))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 1294 2696 (by decide +kernel)) (Block.ok.part holds15_19 0 1853 (by decide +kernel)))

theorem holds14_15 : Block.ok 20 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_17 809 3180) (Block.part data15_18 0 1294))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 809 3180 (by decide +kernel)) (Block.ok.part holds15_18 0 1294 (by decide +kernel)))

theorem holds14_14 : Block.ok 20 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_16 411 3579) (Block.part data15_17 0 809))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 411 3579 (by decide +kernel)) (Block.ok.part holds15_17 0 809 (by decide +kernel)))

theorem holds14_13 : Block.ok 20 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_14 3907 83) (Block.add data15_15 (Block.part data15_16 0 411)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 3907 83 (by decide +kernel)) (Block.ok.add holds15_15 (Block.ok.part holds15_16 0 411 (by decide +kernel))))

theorem holds14_12 : Block.ok 20 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_13 3253 737) (Block.part data15_14 0 3907))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 3253 737 (by decide +kernel)) (Block.ok.part holds15_14 0 3907 (by decide +kernel)))
