module

public import PeakReview.Proofs.Edge16S110S006.Part00013

/-! Terminal root 16. The kernel checks every transition on 166,445 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 1786 2115) (Block.part data7_4 0 1005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1786 2115 (by decide +kernel)) (Block.ok.part holds7_4 0 1005 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 2366 1536) (Block.part data7_3 0 1786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2366 1536 (by decide +kernel)) (Block.ok.part holds7_3 0 1786 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 2994 907) (Block.part data7_2 0 2366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2994 907 (by decide +kernel)) (Block.ok.part holds7_2 0 2366 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3543 358) (Block.part data7_1 0 2994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3543 358 (by decide +kernel)) (Block.ok.part holds7_1 0 2994 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3543)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3543 (by decide +kernel))

theorem holds5_26 : Block.ok 16 data5_26 :=
  Block.pass (b := (Block.add (Block.part data6_26 3542 372) data6_27)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_26 3542 372 (by decide +kernel)) holds6_27)

theorem holds5_25 : Block.ok 16 data5_25 :=
  Block.pass (b := (Block.add (Block.part data6_25 3192 721) (Block.part data6_26 0 3542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 3192 721 (by decide +kernel)) (Block.ok.part holds6_26 0 3542 (by decide +kernel)))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_24 2890 1024) (Block.part data6_25 0 3192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 2890 1024 (by decide +kernel)) (Block.ok.part holds6_25 0 3192 (by decide +kernel)))

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_23 2643 1271) (Block.part data6_24 0 2890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 2643 1271 (by decide +kernel)) (Block.ok.part holds6_24 0 2890 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_22 2463 1450) (Block.part data6_23 0 2643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 2463 1450 (by decide +kernel)) (Block.ok.part holds6_23 0 2643 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_21 2399 1515) (Block.part data6_22 0 2463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 2399 1515 (by decide +kernel)) (Block.ok.part holds6_22 0 2463 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_20 2377 1536) (Block.part data6_21 0 2399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 2377 1536 (by decide +kernel)) (Block.ok.part holds6_21 0 2399 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_19 2590 1324) (Block.part data6_20 0 2377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 2590 1324 (by decide +kernel)) (Block.ok.part holds6_20 0 2377 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_18 2891 1023) (Block.part data6_19 0 2590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 2891 1023 (by decide +kernel)) (Block.ok.part holds6_19 0 2590 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_17 3050 863) (Block.part data6_18 0 2891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 3050 863 (by decide +kernel)) (Block.ok.part holds6_18 0 2891 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_16 3163 751) (Block.part data6_17 0 3050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 3163 751 (by decide +kernel)) (Block.ok.part holds6_17 0 3050 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_15 3098 815) (Block.part data6_16 0 3163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 3098 815 (by decide +kernel)) (Block.ok.part holds6_16 0 3163 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_14 2997 917) (Block.part data6_15 0 3098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 2997 917 (by decide +kernel)) (Block.ok.part holds6_15 0 3098 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_13 2812 1102) (Block.part data6_14 0 2997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 2812 1102 (by decide +kernel)) (Block.ok.part holds6_14 0 2997 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_12 2595 1318) (Block.part data6_13 0 2812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 2595 1318 (by decide +kernel)) (Block.ok.part holds6_13 0 2812 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_11 2298 1616) (Block.part data6_12 0 2595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 2298 1616 (by decide +kernel)) (Block.ok.part holds6_12 0 2595 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_10 1980 1933) (Block.part data6_11 0 2298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 1980 1933 (by decide +kernel)) (Block.ok.part holds6_11 0 2298 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_9 1805 2109) (Block.part data6_10 0 1980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 1805 2109 (by decide +kernel)) (Block.ok.part holds6_10 0 1980 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_8 1417 2497) (Block.part data6_9 0 1805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 1417 2497 (by decide +kernel)) (Block.ok.part holds6_9 0 1805 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_7 1138 2775) (Block.part data6_8 0 1417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 1138 2775 (by decide +kernel)) (Block.ok.part holds6_8 0 1417 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 817 3097) (Block.part data6_7 0 1138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 817 3097 (by decide +kernel)) (Block.ok.part holds6_7 0 1138 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 667 3246) (Block.part data6_6 0 817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 667 3246 (by decide +kernel)) (Block.ok.part holds6_6 0 817 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 619 3295) (Block.part data6_5 0 667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 619 3295 (by decide +kernel)) (Block.ok.part holds6_5 0 667 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 592 3322) (Block.part data6_4 0 619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 592 3322 (by decide +kernel)) (Block.ok.part holds6_4 0 619 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 408 3505) (Block.part data6_3 0 592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 408 3505 (by decide +kernel)) (Block.ok.part holds6_3 0 592 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 192 3722) (Block.part data6_2 0 408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 192 3722 (by decide +kernel)) (Block.ok.part holds6_2 0 408 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 192 (by decide +kernel)))

theorem holds4_22 : Block.ok 16 data4_22 :=
  Block.pass (b := (Block.add (Block.part data5_25 3188 791) data5_26)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_25 3188 791 (by decide +kernel)) holds5_26)

theorem holds4_21 : Block.ok 16 data4_21 :=
  Block.pass (b := (Block.add (Block.part data5_24 2330 1649) (Block.part data5_25 0 3188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_24 2330 1649 (by decide +kernel)) (Block.ok.part holds5_25 0 3188 (by decide +kernel)))

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_23 1590 2389) (Block.part data5_24 0 2330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_23 1590 2389 (by decide +kernel)) (Block.ok.part holds5_24 0 2330 (by decide +kernel)))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_22 841 3138) (Block.part data5_23 0 1590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_22 841 3138 (by decide +kernel)) (Block.ok.part holds5_23 0 1590 (by decide +kernel)))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_21 193 3786) (Block.part data5_22 0 841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 193 3786 (by decide +kernel)) (Block.ok.part holds5_22 0 841 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_19 3517 462) (Block.add data5_20 (Block.part data5_21 0 193)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 3517 462 (by decide +kernel)) (Block.ok.add holds5_20 (Block.ok.part holds5_21 0 193 (by decide +kernel))))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_18 3007 972) (Block.part data5_19 0 3517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 3007 972 (by decide +kernel)) (Block.ok.part holds5_19 0 3517 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_17 2472 1507) (Block.part data5_18 0 3007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 2472 1507 (by decide +kernel)) (Block.ok.part holds5_18 0 3007 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_16 1783 2196) (Block.part data5_17 0 2472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 1783 2196 (by decide +kernel)) (Block.ok.part holds5_17 0 2472 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_15 1156 2823) (Block.part data5_16 0 1783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 1156 2823 (by decide +kernel)) (Block.ok.part holds5_16 0 1783 (by decide +kernel)))
