module

public import PeakReview.Proofs.Edge16S107S009.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,022 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_3 3522 392) (Block.part data8_4 0 2452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3522 392 (by decide +kernel)) (Block.ok.part holds8_4 0 2452 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.part data8_3 602 2920)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 602 2920 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 1576 2339) (Block.part data8_3 0 602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 1576 2339 (by decide +kernel)) (Block.ok.part holds8_3 0 602 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 2419 1495) (Block.part data8_2 0 1576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2419 1495 (by decide +kernel)) (Block.ok.part holds8_2 0 1576 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3109 805) (Block.part data8_1 0 2419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3109 805 (by decide +kernel)) (Block.ok.part holds8_1 0 2419 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3109)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3109 (by decide +kernel))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.part data7_21 301 3572)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_21 301 3572 (by decide +kernel))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_20 605 3267) (Block.part data7_21 0 301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 605 3267 (by decide +kernel)) (Block.ok.part holds7_21 0 301 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_19 873 3000) (Block.part data7_20 0 605))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 873 3000 (by decide +kernel)) (Block.ok.part holds7_20 0 605 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_18 1228 2644) (Block.part data7_19 0 873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 1228 2644 (by decide +kernel)) (Block.ok.part holds7_19 0 873 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_17 1542 2331) (Block.part data7_18 0 1228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 1542 2331 (by decide +kernel)) (Block.ok.part holds7_18 0 1228 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_16 1964 1908) (Block.part data7_17 0 1542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 1964 1908 (by decide +kernel)) (Block.ok.part holds7_17 0 1542 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_15 2395 1478) (Block.part data7_16 0 1964))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 2395 1478 (by decide +kernel)) (Block.ok.part holds7_16 0 1964 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_14 2768 1104) (Block.part data7_15 0 2395))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 2768 1104 (by decide +kernel)) (Block.ok.part holds7_15 0 2395 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_13 3067 806) (Block.part data7_14 0 2768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 3067 806 (by decide +kernel)) (Block.ok.part holds7_14 0 2768 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_12 3453 419) (Block.part data7_13 0 3067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 3453 419 (by decide +kernel)) (Block.ok.part holds7_13 0 3067 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_11 3834 38) (Block.part data7_12 0 3453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 3834 38 (by decide +kernel)) (Block.ok.part holds7_12 0 3453 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.part data7_11 294 3540)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_11 294 3540 (by decide +kernel))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_10 555 3318) (Block.part data7_11 0 294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 555 3318 (by decide +kernel)) (Block.ok.part holds7_11 0 294 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_9 820 3052) (Block.part data7_10 0 555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 820 3052 (by decide +kernel)) (Block.ok.part holds7_10 0 555 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_8 1002 2871) (Block.part data7_9 0 820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 1002 2871 (by decide +kernel)) (Block.ok.part holds7_9 0 820 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_7 1131 2741) (Block.part data7_8 0 1002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 1131 2741 (by decide +kernel)) (Block.ok.part holds7_8 0 1002 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_6 1148 2725) (Block.part data7_7 0 1131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 1148 2725 (by decide +kernel)) (Block.ok.part holds7_7 0 1131 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_5 1058 2814) (Block.part data7_6 0 1148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 1058 2814 (by decide +kernel)) (Block.ok.part holds7_6 0 1148 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 995 2878) (Block.part data7_5 0 1058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 995 2878 (by decide +kernel)) (Block.ok.part holds7_5 0 1058 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 828 3044) (Block.part data7_4 0 995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 828 3044 (by decide +kernel)) (Block.ok.part holds7_4 0 995 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 638 3235) (Block.part data7_3 0 828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 638 3235 (by decide +kernel)) (Block.ok.part holds7_3 0 828 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 313 3559) (Block.part data7_2 0 638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 313 3559 (by decide +kernel)) (Block.ok.part holds7_2 0 638 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 313 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.part data6_22 79 3939)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_22 79 3939 (by decide +kernel))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_21 207 3811) (Block.part data6_22 0 79))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 207 3811 (by decide +kernel)) (Block.ok.part holds6_22 0 79 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_20 162 3856) (Block.part data6_21 0 207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 162 3856 (by decide +kernel)) (Block.ok.part holds6_21 0 207 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_19 161 3857) (Block.part data6_20 0 162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 161 3857 (by decide +kernel)) (Block.ok.part holds6_20 0 162 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_18 239 3778) (Block.part data6_19 0 161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 239 3778 (by decide +kernel)) (Block.ok.part holds6_19 0 161 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_17 231 3787) (Block.part data6_18 0 239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 231 3787 (by decide +kernel)) (Block.ok.part holds6_18 0 239 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_16 310 3708) (Block.part data6_17 0 231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 310 3708 (by decide +kernel)) (Block.ok.part holds6_17 0 231 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_15 316 3702) (Block.part data6_16 0 310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 316 3702 (by decide +kernel)) (Block.ok.part holds6_16 0 310 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_14 222 3796) (Block.part data6_15 0 316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 222 3796 (by decide +kernel)) (Block.ok.part holds6_15 0 316 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_13 45 3972) (Block.part data6_14 0 222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 45 3972 (by decide +kernel)) (Block.ok.part holds6_14 0 222 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_11 3933 85) (Block.add data6_12 (Block.part data6_13 0 45)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 3933 85 (by decide +kernel)) (Block.ok.add holds6_12 (Block.ok.part holds6_13 0 45 (by decide +kernel))))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_10 3698 320) (Block.part data6_11 0 3933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 3698 320 (by decide +kernel)) (Block.ok.part holds6_11 0 3933 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_9 3598 419) (Block.part data6_10 0 3698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 3598 419 (by decide +kernel)) (Block.ok.part holds6_10 0 3698 (by decide +kernel)))
