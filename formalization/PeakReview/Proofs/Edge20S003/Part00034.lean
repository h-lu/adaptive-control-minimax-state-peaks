module

public import PeakReview.Proofs.Edge20S003.Part00027

/-! Terminal root 20. The kernel checks every transition on 166,749 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_21 : Block.ok 20 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_21 133 3885) (Block.part data17_22 0 197))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 133 3885 (by decide +kernel)) (Block.ok.part holds17_22 0 197 (by decide +kernel)))

theorem holds16_20 : Block.ok 20 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_20 109 3910) (Block.part data17_21 0 133))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 109 3910 (by decide +kernel)) (Block.ok.part holds17_21 0 133 (by decide +kernel)))

theorem holds16_19 : Block.ok 20 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_19 144 3874) (Block.part data17_20 0 109))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 144 3874 (by decide +kernel)) (Block.ok.part holds17_20 0 109 (by decide +kernel)))

theorem holds16_18 : Block.ok 20 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_18 99 3919) (Block.part data17_19 0 144))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 99 3919 (by decide +kernel)) (Block.ok.part holds17_19 0 144 (by decide +kernel)))

theorem holds16_17 : Block.ok 20 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_16 3914 104) (Block.add data17_17 (Block.part data17_18 0 99)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 3914 104 (by decide +kernel)) (Block.ok.add holds17_17 (Block.ok.part holds17_18 0 99 (by decide +kernel))))

theorem holds16_16 : Block.ok 20 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_15 3793 225) (Block.part data17_16 0 3914))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 3793 225 (by decide +kernel)) (Block.ok.part holds17_16 0 3914 (by decide +kernel)))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_14 3719 299) (Block.part data17_15 0 3793))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 3719 299 (by decide +kernel)) (Block.ok.part holds17_15 0 3793 (by decide +kernel)))

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_13 3694 324) (Block.part data17_14 0 3719))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 3694 324 (by decide +kernel)) (Block.ok.part holds17_14 0 3719 (by decide +kernel)))

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_12 3643 375) (Block.part data17_13 0 3694))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3643 375 (by decide +kernel)) (Block.ok.part holds17_13 0 3694 (by decide +kernel)))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_11 3645 373) (Block.part data17_12 0 3643))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 3645 373 (by decide +kernel)) (Block.ok.part holds17_12 0 3643 (by decide +kernel)))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_10 3639 380) (Block.part data17_11 0 3645))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 3639 380 (by decide +kernel)) (Block.ok.part holds17_11 0 3645 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_9 3508 510) (Block.part data17_10 0 3639))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 3508 510 (by decide +kernel)) (Block.ok.part holds17_10 0 3639 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_8 3438 580) (Block.part data17_9 0 3508))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 3438 580 (by decide +kernel)) (Block.ok.part holds17_9 0 3508 (by decide +kernel)))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_7 3465 553) (Block.part data17_8 0 3438))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3465 553 (by decide +kernel)) (Block.ok.part holds17_8 0 3438 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_6 3596 422) (Block.part data17_7 0 3465))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 3596 422 (by decide +kernel)) (Block.ok.part holds17_7 0 3465 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_5 3696 322) (Block.part data17_6 0 3596))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 3696 322 (by decide +kernel)) (Block.ok.part holds17_6 0 3596 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_4 3645 373) (Block.part data17_5 0 3696))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 3645 373 (by decide +kernel)) (Block.ok.part holds17_5 0 3696 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_3 3569 449) (Block.part data17_4 0 3645))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3569 449 (by decide +kernel)) (Block.ok.part holds17_4 0 3645 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_2 3566 452) (Block.part data17_3 0 3569))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 3566 452 (by decide +kernel)) (Block.ok.part holds17_3 0 3569 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 3564 454) (Block.part data17_2 0 3566))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 3564 454 (by decide +kernel)) (Block.ok.part holds17_2 0 3566 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3781 237) (Block.part data17_1 0 3564))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3781 237 (by decide +kernel)) (Block.ok.part holds17_1 0 3564 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3781)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3781 (by decide +kernel))

theorem holds15_28 : Block.ok 20 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_29 3582 397) data16_30)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 3582 397 (by decide +kernel)) holds16_30)

theorem holds15_27 : Block.ok 20 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_28 3328 651) (Block.part data16_29 0 3582))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 3328 651 (by decide +kernel)) (Block.ok.part holds16_29 0 3582 (by decide +kernel)))

theorem holds15_26 : Block.ok 20 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_27 3112 867) (Block.part data16_28 0 3328))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 3112 867 (by decide +kernel)) (Block.ok.part holds16_28 0 3328 (by decide +kernel)))

theorem holds15_25 : Block.ok 20 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_26 2744 1235) (Block.part data16_27 0 3112))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 2744 1235 (by decide +kernel)) (Block.ok.part holds16_27 0 3112 (by decide +kernel)))

theorem holds15_24 : Block.ok 20 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_25 2391 1587) (Block.part data16_26 0 2744))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 2391 1587 (by decide +kernel)) (Block.ok.part holds16_26 0 2744 (by decide +kernel)))

theorem holds15_23 : Block.ok 20 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_24 2014 1965) (Block.part data16_25 0 2391))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 2014 1965 (by decide +kernel)) (Block.ok.part holds16_25 0 2391 (by decide +kernel)))

theorem holds15_22 : Block.ok 20 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_23 1760 2219) (Block.part data16_24 0 2014))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 1760 2219 (by decide +kernel)) (Block.ok.part holds16_24 0 2014 (by decide +kernel)))

theorem holds15_21 : Block.ok 20 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_22 1327 2652) (Block.part data16_23 0 1760))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 1327 2652 (by decide +kernel)) (Block.ok.part holds16_23 0 1760 (by decide +kernel)))

theorem holds15_20 : Block.ok 20 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_21 984 2995) (Block.part data16_22 0 1327))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 984 2995 (by decide +kernel)) (Block.ok.part holds16_22 0 1327 (by decide +kernel)))

theorem holds15_19 : Block.ok 20 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_20 603 3375) (Block.part data16_21 0 984))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 603 3375 (by decide +kernel)) (Block.ok.part holds16_21 0 984 (by decide +kernel)))

theorem holds15_18 : Block.ok 20 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_19 169 3810) (Block.part data16_20 0 603))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 169 3810 (by decide +kernel)) (Block.ok.part holds16_20 0 603 (by decide +kernel)))

theorem holds15_17 : Block.ok 20 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_17 3729 250) (Block.add data16_18 (Block.part data16_19 0 169)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 3729 250 (by decide +kernel)) (Block.ok.add holds16_18 (Block.ok.part holds16_19 0 169 (by decide +kernel))))

theorem holds15_16 : Block.ok 20 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_16 3297 682) (Block.part data16_17 0 3729))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 3297 682 (by decide +kernel)) (Block.ok.part holds16_17 0 3729 (by decide +kernel)))

theorem holds15_15 : Block.ok 20 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_15 2949 1029) (Block.part data16_16 0 3297))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 2949 1029 (by decide +kernel)) (Block.ok.part holds16_16 0 3297 (by decide +kernel)))

theorem holds15_14 : Block.ok 20 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_14 2638 1341) (Block.part data16_15 0 2949))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 2638 1341 (by decide +kernel)) (Block.ok.part holds16_15 0 2949 (by decide +kernel)))

theorem holds15_13 : Block.ok 20 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_13 2203 1776) (Block.part data16_14 0 2638))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 2203 1776 (by decide +kernel)) (Block.ok.part holds16_14 0 2638 (by decide +kernel)))

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_12 1950 2029) (Block.part data16_13 0 2203))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 1950 2029 (by decide +kernel)) (Block.ok.part holds16_13 0 2203 (by decide +kernel)))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_11 1749 2230) (Block.part data16_12 0 1950))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1749 2230 (by decide +kernel)) (Block.ok.part holds16_12 0 1950 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_10 1430 2548) (Block.part data16_11 0 1749))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 1430 2548 (by decide +kernel)) (Block.ok.part holds16_11 0 1749 (by decide +kernel)))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_9 1250 2729) (Block.part data16_10 0 1430))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 1250 2729 (by decide +kernel)) (Block.ok.part holds16_10 0 1430 (by decide +kernel)))
