module

public import PeakReview.Proofs.Edge16S075.Part00076

/-! Terminal root 16. The kernel checks every transition on 165,343 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 601 3375) (Block.part data17_8 0 1380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 601 3375 (by decide +kernel)) (Block.ok.part holds17_8 0 1380 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 3819 157) (Block.add data17_6 (Block.part data17_7 0 601)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 3819 157 (by decide +kernel)) (Block.ok.add holds17_6 (Block.ok.part holds17_7 0 601 (by decide +kernel))))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 3147 829) (Block.part data17_5 0 3819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 3147 829 (by decide +kernel)) (Block.ok.part holds17_5 0 3819 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 2477 1499) (Block.part data17_4 0 3147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 2477 1499 (by decide +kernel)) (Block.ok.part holds17_4 0 3147 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 1662 2314) (Block.part data17_3 0 2477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 1662 2314 (by decide +kernel)) (Block.ok.part holds17_3 0 2477 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 872 3104) (Block.part data17_2 0 1662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 872 3104 (by decide +kernel)) (Block.ok.part holds17_2 0 1662 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 872 (by decide +kernel)))

theorem holds15_27 : Block.ok 16 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_36 2140 1826) data16_37)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_36 2140 1826 (by decide +kernel)) holds16_37)

theorem holds15_26 : Block.ok 16 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_35 460 3506) (Block.part data16_36 0 2140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_35 460 3506 (by decide +kernel)) (Block.ok.part holds16_36 0 2140 (by decide +kernel)))

theorem holds15_25 : Block.ok 16 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_33 2886 1080) (Block.add data16_34 (Block.part data16_35 0 460)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_33 2886 1080 (by decide +kernel)) (Block.ok.add holds16_34 (Block.ok.part holds16_35 0 460 (by decide +kernel))))

theorem holds15_24 : Block.ok 16 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_32 1267 2700) (Block.part data16_33 0 2886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_32 1267 2700 (by decide +kernel)) (Block.ok.part holds16_33 0 2886 (by decide +kernel)))

theorem holds15_23 : Block.ok 16 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_30 3485 481) (Block.add data16_31 (Block.part data16_32 0 1267)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_30 3485 481 (by decide +kernel)) (Block.ok.add holds16_31 (Block.ok.part holds16_32 0 1267 (by decide +kernel))))

theorem holds15_22 : Block.ok 16 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_29 1768 2198) (Block.part data16_30 0 3485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 1768 2198 (by decide +kernel)) (Block.ok.part holds16_30 0 3485 (by decide +kernel)))

theorem holds15_21 : Block.ok 16 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_28 245 3721) (Block.part data16_29 0 1768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 245 3721 (by decide +kernel)) (Block.ok.part holds16_29 0 1768 (by decide +kernel)))

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_26 2566 1400) (Block.add data16_27 (Block.part data16_28 0 245)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 2566 1400 (by decide +kernel)) (Block.ok.add holds16_27 (Block.ok.part holds16_28 0 245 (by decide +kernel))))

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_25 985 2981) (Block.part data16_26 0 2566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 985 2981 (by decide +kernel)) (Block.ok.part holds16_26 0 2566 (by decide +kernel)))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_23 3386 580) (Block.add data16_24 (Block.part data16_25 0 985)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 3386 580 (by decide +kernel)) (Block.ok.add holds16_24 (Block.ok.part holds16_25 0 985 (by decide +kernel))))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_22 1941 2025) (Block.part data16_23 0 3386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 1941 2025 (by decide +kernel)) (Block.ok.part holds16_23 0 3386 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_21 438 3529) (Block.part data16_22 0 1941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 438 3529 (by decide +kernel)) (Block.ok.part holds16_22 0 1941 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_19 2931 1035) (Block.add data16_20 (Block.part data16_21 0 438)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 2931 1035 (by decide +kernel)) (Block.ok.add holds16_20 (Block.ok.part holds16_21 0 438 (by decide +kernel))))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_18 1606 2360) (Block.part data16_19 0 2931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 1606 2360 (by decide +kernel)) (Block.ok.part holds16_19 0 2931 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_17 221 3745) (Block.part data16_18 0 1606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 221 3745 (by decide +kernel)) (Block.ok.part holds16_18 0 1606 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_15 2880 1086) (Block.add data16_16 (Block.part data16_17 0 221)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 2880 1086 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 221 (by decide +kernel))))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_14 1661 2305) (Block.part data16_15 0 2880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 1661 2305 (by decide +kernel)) (Block.ok.part holds16_15 0 2880 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 241 3725) (Block.part data16_14 0 1661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 241 3725 (by decide +kernel)) (Block.ok.part holds16_14 0 1661 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_11 3008 958) (Block.add data16_12 (Block.part data16_13 0 241)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 3008 958 (by decide +kernel)) (Block.ok.add holds16_12 (Block.ok.part holds16_13 0 241 (by decide +kernel))))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 1810 2157) (Block.part data16_11 0 3008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 1810 2157 (by decide +kernel)) (Block.ok.part holds16_11 0 3008 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 454 3512) (Block.part data16_10 0 1810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 454 3512 (by decide +kernel)) (Block.ok.part holds16_10 0 1810 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 3289 677) (Block.add data16_8 (Block.part data16_9 0 454)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 3289 677 (by decide +kernel)) (Block.ok.add holds16_8 (Block.ok.part holds16_9 0 454 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 2051 1915) (Block.part data16_7 0 3289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2051 1915 (by decide +kernel)) (Block.ok.part holds16_7 0 3289 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 735 3232) (Block.part data16_6 0 2051))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 735 3232 (by decide +kernel)) (Block.ok.part holds16_6 0 2051 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 3484 482) (Block.add data16_4 (Block.part data16_5 0 735)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 3484 482 (by decide +kernel)) (Block.ok.add holds16_4 (Block.ok.part holds16_5 0 735 (by decide +kernel))))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2330 1636) (Block.part data16_3 0 3484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2330 1636 (by decide +kernel)) (Block.ok.part holds16_3 0 3484 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1132 2834) (Block.part data16_2 0 2330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1132 2834 (by decide +kernel)) (Block.ok.part holds16_2 0 2330 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1132 (by decide +kernel)))

theorem holds14_19 : Block.ok 16 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_26 2197 1734) data15_27)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_26 2197 1734 (by decide +kernel)) holds15_27)

theorem holds14_18 : Block.ok 16 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_25 561 3370) (Block.part data15_26 0 2197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 561 3370 (by decide +kernel)) (Block.ok.part holds15_26 0 2197 (by decide +kernel)))

theorem holds14_17 : Block.ok 16 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_23 2899 1032) (Block.add data15_24 (Block.part data15_25 0 561)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 2899 1032 (by decide +kernel)) (Block.ok.add holds15_24 (Block.ok.part holds15_25 0 561 (by decide +kernel))))

theorem holds14_16 : Block.ok 16 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_22 1250 2681) (Block.part data15_23 0 2899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 1250 2681 (by decide +kernel)) (Block.ok.part holds15_23 0 2899 (by decide +kernel)))

theorem holds14_15 : Block.ok 16 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_20 3612 319) (Block.add data15_21 (Block.part data15_22 0 1250)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 3612 319 (by decide +kernel)) (Block.ok.add holds15_21 (Block.ok.part holds15_22 0 1250 (by decide +kernel))))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_19 2051 1880) (Block.part data15_20 0 3612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 2051 1880 (by decide +kernel)) (Block.ok.part holds15_20 0 3612 (by decide +kernel)))

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_18 388 3544) (Block.part data15_19 0 2051))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 388 3544 (by decide +kernel)) (Block.ok.part holds15_19 0 2051 (by decide +kernel)))
