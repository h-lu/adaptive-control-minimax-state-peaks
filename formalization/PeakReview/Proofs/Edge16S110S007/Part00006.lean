module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S110S007.Data

/-! Terminal root 16. The kernel checks every transition on 162,426 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := data17_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds17_0

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := data16_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.part data15_0 1168 945)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 1168 945 (by decide +kernel))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.part data15_0 0 1168)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 0 1168 (by decide +kernel))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_0 2402 63) data14_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_0 2402 63 (by decide +kernel)) holds14_1)

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 2402)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 2402 (by decide +kernel))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.part data13_1 1662 2268)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_1 1662 2268 (by decide +kernel))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_0 3175 754) (Block.part data13_1 0 1662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 3175 754 (by decide +kernel)) (Block.ok.part holds13_1 0 1662 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.part data13_0 1204 1971)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 1204 1971 (by decide +kernel))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 1204)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 1204 (by decide +kernel))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.part data12_3 1510 2288)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_3 1510 2288 (by decide +kernel))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_2 2915 882) (Block.part data12_3 0 1510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 2915 882 (by decide +kernel)) (Block.ok.part holds12_3 0 1510 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.part data12_2 531 2384)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_2 531 2384 (by decide +kernel))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_1 2521 1277) (Block.part data12_2 0 531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 2521 1277 (by decide +kernel)) (Block.ok.part holds12_2 0 531 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.part data12_1 573 1948)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 573 1948 (by decide +kernel))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_0 2617 1180) (Block.part data12_1 0 573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 2617 1180 (by decide +kernel)) (Block.ok.part holds12_1 0 573 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.part data12_0 1082 1535)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 1082 1535 (by decide +kernel))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1082)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1082 (by decide +kernel))

theorem holds10_12 : Block.ok 16 data10_12 :=
  Block.pass (b := (Block.part data11_7 952 2782)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_7 952 2782 (by decide +kernel))

theorem holds10_11 : Block.ok 16 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_6 2056 1678) (Block.part data11_7 0 952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 2056 1678 (by decide +kernel)) (Block.ok.part holds11_7 0 952 (by decide +kernel)))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_5 2808 925) (Block.part data11_6 0 2056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 2808 925 (by decide +kernel)) (Block.ok.part holds11_6 0 2056 (by decide +kernel)))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.part data11_5 143 2665)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_5 143 2665 (by decide +kernel))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_4 1823 1911) (Block.part data11_5 0 143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 1823 1911 (by decide +kernel)) (Block.ok.part holds11_5 0 143 (by decide +kernel)))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_3 3143 591) (Block.part data11_4 0 1823))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3143 591 (by decide +kernel)) (Block.ok.part holds11_4 0 1823 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.part data11_3 714 2429)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 714 2429 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_2 2212 1521) (Block.part data11_3 0 714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 2212 1521 (by decide +kernel)) (Block.ok.part holds11_3 0 714 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_1 3454 280) (Block.part data11_2 0 2212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3454 280 (by decide +kernel)) (Block.ok.part holds11_2 0 2212 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.part data11_1 1190 2264)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 1190 2264 (by decide +kernel))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_0 3084 649) (Block.part data11_1 0 1190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3084 649 (by decide +kernel)) (Block.ok.part holds11_1 0 1190 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1412 1672)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1412 1672 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1412)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1412 (by decide +kernel))

theorem holds9_21 : Block.ok 16 data9_21 :=
  Block.pass (b := (Block.part data10_12 1400 2552)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_12 1400 2552 (by decide +kernel))

theorem holds9_20 : Block.ok 16 data9_20 :=
  Block.pass (b := (Block.add (Block.part data10_11 2867 1085) (Block.part data10_12 0 1400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 2867 1085 (by decide +kernel)) (Block.ok.part holds10_12 0 1400 (by decide +kernel)))

theorem holds9_19 : Block.ok 16 data9_19 :=
  Block.pass (b := (Block.part data10_11 452 2415)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_11 452 2415 (by decide +kernel))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.add (Block.part data10_10 1670 2281) (Block.part data10_11 0 452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 1670 2281 (by decide +kernel)) (Block.ok.part holds10_11 0 452 (by decide +kernel)))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.add (Block.part data10_9 2783 1169) (Block.part data10_10 0 1670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 2783 1169 (by decide +kernel)) (Block.ok.part holds10_10 0 1670 (by decide +kernel)))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.part data10_9 83 2700)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_9 83 2700 (by decide +kernel))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_8 1676 2276) (Block.part data10_9 0 83))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 1676 2276 (by decide +kernel)) (Block.ok.part holds10_9 0 83 (by decide +kernel)))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_7 3573 378) (Block.part data10_8 0 1676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3573 378 (by decide +kernel)) (Block.ok.part holds10_8 0 1676 (by decide +kernel)))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.part data10_7 1364 2209)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 1364 2209 (by decide +kernel))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_6 2766 1186) (Block.part data10_7 0 1364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 2766 1186 (by decide +kernel)) (Block.ok.part holds10_7 0 1364 (by decide +kernel)))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.part data10_6 268 2498)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 268 2498 (by decide +kernel))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_5 1869 2082) (Block.part data10_6 0 268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 1869 2082 (by decide +kernel)) (Block.ok.part holds10_6 0 268 (by decide +kernel)))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_4 3432 520) (Block.part data10_5 0 1869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 3432 520 (by decide +kernel)) (Block.ok.part holds10_5 0 1869 (by decide +kernel)))
