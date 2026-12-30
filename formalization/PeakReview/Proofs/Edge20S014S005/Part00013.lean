module

public import PeakReview.Proofs.Edge20S014S005.Part00006

/-! Terminal root 20. The kernel checks every transition on 157,023 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_7 : Block.ok 20 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_6 2484 1358) (Block.part data7_7 0 2655))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2484 1358 (by decide +kernel)) (Block.ok.part holds7_7 0 2655 (by decide +kernel)))

theorem holds6_6 : Block.ok 20 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_5 2679 1164) (Block.part data7_6 0 2484))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2679 1164 (by decide +kernel)) (Block.ok.part holds7_6 0 2484 (by decide +kernel)))

theorem holds6_5 : Block.ok 20 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_4 3155 687) (Block.part data7_5 0 2679))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3155 687 (by decide +kernel)) (Block.ok.part holds7_5 0 2679 (by decide +kernel)))

theorem holds6_4 : Block.ok 20 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 3230 612) (Block.part data7_4 0 3155))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3230 612 (by decide +kernel)) (Block.ok.part holds7_4 0 3155 (by decide +kernel)))

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 3004 839) (Block.part data7_3 0 3230))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3004 839 (by decide +kernel)) (Block.ok.part holds7_3 0 3230 (by decide +kernel)))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 2890 952) (Block.part data7_2 0 3004))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2890 952 (by decide +kernel)) (Block.ok.part holds7_2 0 3004 (by decide +kernel)))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3044 798) (Block.part data7_1 0 2890))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3044 798 (by decide +kernel)) (Block.ok.part holds7_1 0 2890 (by decide +kernel)))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3044)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3044 (by decide +kernel))

theorem holds5_10 : Block.ok 20 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_9 3098 580) data6_10)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 3098 580 (by decide +kernel)) holds6_10)

theorem holds5_9 : Block.ok 20 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_8 2592 1087) (Block.part data6_9 0 3098))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 2592 1087 (by decide +kernel)) (Block.ok.part holds6_9 0 3098 (by decide +kernel)))

theorem holds5_8 : Block.ok 20 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_7 2302 1376) (Block.part data6_8 0 2592))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 2302 1376 (by decide +kernel)) (Block.ok.part holds6_8 0 2592 (by decide +kernel)))

theorem holds5_7 : Block.ok 20 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_6 2196 1483) (Block.part data6_7 0 2302))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2196 1483 (by decide +kernel)) (Block.ok.part holds6_7 0 2302 (by decide +kernel)))

theorem holds5_6 : Block.ok 20 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_5 2393 1285) (Block.part data6_6 0 2196))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2393 1285 (by decide +kernel)) (Block.ok.part holds6_6 0 2196 (by decide +kernel)))

theorem holds5_5 : Block.ok 20 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_4 2703 976) (Block.part data6_5 0 2393))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2703 976 (by decide +kernel)) (Block.ok.part holds6_5 0 2393 (by decide +kernel)))

theorem holds5_4 : Block.ok 20 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_3 2654 1024) (Block.part data6_4 0 2703))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2654 1024 (by decide +kernel)) (Block.ok.part holds6_4 0 2703 (by decide +kernel)))

theorem holds5_3 : Block.ok 20 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_2 2546 1133) (Block.part data6_3 0 2654))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2546 1133 (by decide +kernel)) (Block.ok.part holds6_3 0 2654 (by decide +kernel)))

theorem holds5_2 : Block.ok 20 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 2624 1054) (Block.part data6_2 0 2546))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2624 1054 (by decide +kernel)) (Block.ok.part holds6_2 0 2546 (by decide +kernel)))

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2907 771) (Block.part data6_1 0 2624))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2907 771 (by decide +kernel)) (Block.ok.part holds6_1 0 2624 (by decide +kernel)))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2907)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2907 (by decide +kernel))

theorem holds4_10 : Block.ok 20 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_9 3151 528) data5_10)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 3151 528 (by decide +kernel)) holds5_10)

theorem holds4_9 : Block.ok 20 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_8 2978 702) (Block.part data5_9 0 3151))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 2978 702 (by decide +kernel)) (Block.ok.part holds5_9 0 3151 (by decide +kernel)))

theorem holds4_8 : Block.ok 20 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_7 2916 763) (Block.part data5_8 0 2978))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 2916 763 (by decide +kernel)) (Block.ok.part holds5_8 0 2978 (by decide +kernel)))

theorem holds4_7 : Block.ok 20 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_6 2667 1013) (Block.part data5_7 0 2916))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 2667 1013 (by decide +kernel)) (Block.ok.part holds5_7 0 2916 (by decide +kernel)))

theorem holds4_6 : Block.ok 20 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_5 2530 1149) (Block.part data5_6 0 2667))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 2530 1149 (by decide +kernel)) (Block.ok.part holds5_6 0 2667 (by decide +kernel)))

theorem holds4_5 : Block.ok 20 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_4 2606 1074) (Block.part data5_5 0 2530))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2606 1074 (by decide +kernel)) (Block.ok.part holds5_5 0 2530 (by decide +kernel)))

theorem holds4_4 : Block.ok 20 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_3 2587 1092) (Block.part data5_4 0 2606))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2587 1092 (by decide +kernel)) (Block.ok.part holds5_4 0 2606 (by decide +kernel)))

theorem holds4_3 : Block.ok 20 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 2556 1124) (Block.part data5_3 0 2587))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2556 1124 (by decide +kernel)) (Block.ok.part holds5_3 0 2587 (by decide +kernel)))

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 2768 911) (Block.part data5_2 0 2556))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2768 911 (by decide +kernel)) (Block.ok.part holds5_2 0 2556 (by decide +kernel)))

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 3179 500) (Block.part data5_1 0 2768))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3179 500 (by decide +kernel)) (Block.ok.part holds5_1 0 2768 (by decide +kernel)))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 3179)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 3179 (by decide +kernel))

theorem holds3_9 : Block.ok 20 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_9 2840 888) data4_10)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 2840 888 (by decide +kernel)) holds4_10)

theorem holds3_8 : Block.ok 20 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_8 2474 1253) (Block.part data4_9 0 2840))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2474 1253 (by decide +kernel)) (Block.ok.part holds4_9 0 2840 (by decide +kernel)))

theorem holds3_7 : Block.ok 20 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_7 1834 1894) (Block.part data4_8 0 2474))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 1834 1894 (by decide +kernel)) (Block.ok.part holds4_8 0 2474 (by decide +kernel)))

theorem holds3_6 : Block.ok 20 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_6 1279 2449) (Block.part data4_7 0 1834))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1279 2449 (by decide +kernel)) (Block.ok.part holds4_7 0 1834 (by decide +kernel)))

theorem holds3_5 : Block.ok 20 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_5 901 2826) (Block.part data4_6 0 1279))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 901 2826 (by decide +kernel)) (Block.ok.part holds4_6 0 1279 (by decide +kernel)))

theorem holds3_4 : Block.ok 20 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 656 3072) (Block.part data4_5 0 901))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 656 3072 (by decide +kernel)) (Block.ok.part holds4_5 0 901 (by decide +kernel)))

theorem holds3_3 : Block.ok 20 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 265 3463) (Block.part data4_4 0 656))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 265 3463 (by decide +kernel)) (Block.ok.part holds4_4 0 656 (by decide +kernel)))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 137 3590) (Block.part data4_3 0 265))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 137 3590 (by decide +kernel)) (Block.ok.part holds4_3 0 265 (by decide +kernel)))

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 85 3643) (Block.part data4_2 0 137))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 85 3643 (by decide +kernel)) (Block.ok.part holds4_2 0 137 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 85))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 85 (by decide +kernel)))

theorem holds2_9 : Block.ok 20 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_8 3696 145) data3_9)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3696 145 (by decide +kernel)) holds3_9)

theorem holds2_8 : Block.ok 20 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_7 3650 192) (Block.part data3_8 0 3696))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 3650 192 (by decide +kernel)) (Block.ok.part holds3_8 0 3696 (by decide +kernel)))
