module

public import PeakReview.Proofs.Edge16S104S006.Part00013

/-! Terminal root 16. The kernel checks every transition on 166,373 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_22 3384 541) (Block.part data6_23 0 3491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 3384 541 (by decide +kernel)) (Block.ok.part holds6_23 0 3491 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_21 3290 635) (Block.part data6_22 0 3384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 3290 635 (by decide +kernel)) (Block.ok.part holds6_22 0 3384 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_20 3131 794) (Block.part data6_21 0 3290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 3131 794 (by decide +kernel)) (Block.ok.part holds6_21 0 3290 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_19 2815 1110) (Block.part data6_20 0 3131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 2815 1110 (by decide +kernel)) (Block.ok.part holds6_20 0 3131 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_18 2461 1464) (Block.part data6_19 0 2815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 2461 1464 (by decide +kernel)) (Block.ok.part holds6_19 0 2815 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_17 2081 1844) (Block.part data6_18 0 2461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 2081 1844 (by decide +kernel)) (Block.ok.part holds6_18 0 2461 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_16 1491 2434) (Block.part data6_17 0 2081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 1491 2434 (by decide +kernel)) (Block.ok.part holds6_17 0 2081 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_15 941 2984) (Block.part data6_16 0 1491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 941 2984 (by decide +kernel)) (Block.ok.part holds6_16 0 1491 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_14 436 3489) (Block.part data6_15 0 941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 436 3489 (by decide +kernel)) (Block.ok.part holds6_15 0 941 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_12 3813 112) (Block.add data6_13 (Block.part data6_14 0 436)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 3813 112 (by decide +kernel)) (Block.ok.add holds6_13 (Block.ok.part holds6_14 0 436 (by decide +kernel))))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_11 3282 643) (Block.part data6_12 0 3813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 3282 643 (by decide +kernel)) (Block.ok.part holds6_12 0 3813 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_10 2913 1012) (Block.part data6_11 0 3282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 2913 1012 (by decide +kernel)) (Block.ok.part holds6_11 0 3282 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_9 2510 1415) (Block.part data6_10 0 2913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 2510 1415 (by decide +kernel)) (Block.ok.part holds6_10 0 2913 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_8 2020 1905) (Block.part data6_9 0 2510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 2020 1905 (by decide +kernel)) (Block.ok.part holds6_9 0 2510 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_7 1409 2516) (Block.part data6_8 0 2020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 1409 2516 (by decide +kernel)) (Block.ok.part holds6_8 0 2020 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 1180 2745) (Block.part data6_7 0 1409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 1180 2745 (by decide +kernel)) (Block.ok.part holds6_7 0 1409 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 813 3112) (Block.part data6_6 0 1180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 813 3112 (by decide +kernel)) (Block.ok.part holds6_6 0 1180 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 551 3374) (Block.part data6_5 0 813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 551 3374 (by decide +kernel)) (Block.ok.part holds6_5 0 813 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 239 3686) (Block.part data6_4 0 551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 239 3686 (by decide +kernel)) (Block.ok.part holds6_4 0 551 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 88 3837) (Block.part data6_3 0 239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 88 3837 (by decide +kernel)) (Block.ok.part holds6_3 0 239 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 58 3867) (Block.part data6_2 0 88))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 58 3867 (by decide +kernel)) (Block.ok.part holds6_2 0 88 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 58))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 58 (by decide +kernel)))

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_23 3420 538) data5_24)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_23 3420 538 (by decide +kernel)) holds5_24)

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_22 2935 1022) (Block.part data5_23 0 3420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_22 2935 1022 (by decide +kernel)) (Block.ok.part holds5_23 0 3420 (by decide +kernel)))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_21 2376 1582) (Block.part data5_22 0 2935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 2376 1582 (by decide +kernel)) (Block.ok.part holds5_22 0 2935 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_20 1960 1998) (Block.part data5_21 0 2376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 1960 1998 (by decide +kernel)) (Block.ok.part holds5_21 0 2376 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_19 1429 2528) (Block.part data5_20 0 1960))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 1429 2528 (by decide +kernel)) (Block.ok.part holds5_20 0 1960 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_18 833 3125) (Block.part data5_19 0 1429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 833 3125 (by decide +kernel)) (Block.ok.part holds5_19 0 1429 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_17 55 3903) (Block.part data5_18 0 833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 55 3903 (by decide +kernel)) (Block.ok.part holds5_18 0 833 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_15 3079 879) (Block.add data5_16 (Block.part data5_17 0 55)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 3079 879 (by decide +kernel)) (Block.ok.add holds5_16 (Block.ok.part holds5_17 0 55 (by decide +kernel))))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_14 2165 1793) (Block.part data5_15 0 3079))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 2165 1793 (by decide +kernel)) (Block.ok.part holds5_15 0 3079 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_13 1135 2822) (Block.part data5_14 0 2165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 1135 2822 (by decide +kernel)) (Block.ok.part holds5_14 0 2165 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_12 129 3829) (Block.part data5_13 0 1135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 129 3829 (by decide +kernel)) (Block.ok.part holds5_13 0 1135 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_10 3085 873) (Block.add data5_11 (Block.part data5_12 0 129)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 3085 873 (by decide +kernel)) (Block.ok.add holds5_11 (Block.ok.part holds5_12 0 129 (by decide +kernel))))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 2002 1956) (Block.part data5_10 0 3085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 2002 1956 (by decide +kernel)) (Block.ok.part holds5_10 0 3085 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 939 3018) (Block.part data5_9 0 2002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 939 3018 (by decide +kernel)) (Block.ok.part holds5_9 0 2002 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 117 3841) (Block.part data5_8 0 939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 117 3841 (by decide +kernel)) (Block.ok.part holds5_8 0 939 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_5 3333 624) (Block.add data5_6 (Block.part data5_7 0 117)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3333 624 (by decide +kernel)) (Block.ok.add holds5_6 (Block.ok.part holds5_7 0 117 (by decide +kernel))))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 2599 1359) (Block.part data5_5 0 3333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2599 1359 (by decide +kernel)) (Block.ok.part holds5_5 0 3333 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 1803 2155) (Block.part data5_4 0 2599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1803 2155 (by decide +kernel)) (Block.ok.part holds5_4 0 2599 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 1045 2912) (Block.part data5_3 0 1803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1045 2912 (by decide +kernel)) (Block.ok.part holds5_3 0 1803 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 536 3422) (Block.part data5_2 0 1045))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 536 3422 (by decide +kernel)) (Block.ok.part holds5_2 0 1045 (by decide +kernel)))
