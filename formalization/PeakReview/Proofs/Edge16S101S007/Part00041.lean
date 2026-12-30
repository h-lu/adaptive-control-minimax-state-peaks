module

public import PeakReview.Proofs.Edge16S101S007.Part00034

/-! Terminal root 16. The kernel checks every transition on 162,642 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_17 2808 1142) (Block.part data5_18 0 3580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 2808 1142 (by decide +kernel)) (Block.ok.part holds5_18 0 3580 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_16 1886 2065) (Block.part data5_17 0 2808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 1886 2065 (by decide +kernel)) (Block.ok.part holds5_17 0 2808 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_15 1074 2877) (Block.part data5_16 0 1886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 1074 2877 (by decide +kernel)) (Block.ok.part holds5_16 0 1886 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_14 218 3732) (Block.part data5_15 0 1074))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 218 3732 (by decide +kernel)) (Block.ok.part holds5_15 0 1074 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_12 3073 878) (Block.add data5_13 (Block.part data5_14 0 218)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 3073 878 (by decide +kernel)) (Block.ok.add holds5_13 (Block.ok.part holds5_14 0 218 (by decide +kernel))))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_11 1920 2031) (Block.part data5_12 0 3073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 1920 2031 (by decide +kernel)) (Block.ok.part holds5_12 0 3073 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_10 666 3284) (Block.part data5_11 0 1920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 666 3284 (by decide +kernel)) (Block.ok.part holds5_11 0 1920 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 3372 579) (Block.add data5_9 (Block.part data5_10 0 666)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 3372 579 (by decide +kernel)) (Block.ok.add holds5_9 (Block.ok.part holds5_10 0 666 (by decide +kernel))))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 2270 1680) (Block.part data5_8 0 3372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 2270 1680 (by decide +kernel)) (Block.ok.part holds5_8 0 3372 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_6 1066 2885) (Block.part data5_7 0 2270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1066 2885 (by decide +kernel)) (Block.ok.part holds5_7 0 2270 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_5 23 3928) (Block.part data5_6 0 1066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 23 3928 (by decide +kernel)) (Block.ok.part holds5_6 0 1066 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 2942 1008) (Block.add data5_4 (Block.part data5_5 0 23)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2942 1008 (by decide +kernel)) (Block.ok.add holds5_4 (Block.ok.part holds5_5 0 23 (by decide +kernel))))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 1907 2044) (Block.part data5_3 0 2942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1907 2044 (by decide +kernel)) (Block.ok.part holds5_3 0 2942 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 925 3026) (Block.part data5_2 0 1907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 925 3026 (by decide +kernel)) (Block.ok.part holds5_2 0 1907 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 925 (by decide +kernel)))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_18 3208 651) data4_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 3208 651 (by decide +kernel)) holds4_19)

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_17 2624 1235) (Block.part data4_18 0 3208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 2624 1235 (by decide +kernel)) (Block.ok.part holds4_18 0 3208 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_16 2060 1799) (Block.part data4_17 0 2624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 2060 1799 (by decide +kernel)) (Block.ok.part holds4_17 0 2624 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_15 1474 2384) (Block.part data4_16 0 2060))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 1474 2384 (by decide +kernel)) (Block.ok.part holds4_16 0 2060 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_14 902 2957) (Block.part data4_15 0 1474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 902 2957 (by decide +kernel)) (Block.ok.part holds4_15 0 1474 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_13 217 3642) (Block.part data4_14 0 902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 217 3642 (by decide +kernel)) (Block.ok.part holds4_14 0 902 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_11 3461 398) (Block.add data4_12 (Block.part data4_13 0 217)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 3461 398 (by decide +kernel)) (Block.ok.add holds4_12 (Block.ok.part holds4_13 0 217 (by decide +kernel))))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_10 2813 1045) (Block.part data4_11 0 3461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 2813 1045 (by decide +kernel)) (Block.ok.part holds4_11 0 3461 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_9 2171 1688) (Block.part data4_10 0 2813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 2171 1688 (by decide +kernel)) (Block.ok.part holds4_10 0 2813 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 1454 2405) (Block.part data4_9 0 2171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 1454 2405 (by decide +kernel)) (Block.ok.part holds4_9 0 2171 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_7 594 3265) (Block.part data4_8 0 1454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 594 3265 (by decide +kernel)) (Block.ok.part holds4_8 0 1454 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_5 3611 247) (Block.add data4_6 (Block.part data4_7 0 594)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3611 247 (by decide +kernel)) (Block.ok.add holds4_6 (Block.ok.part holds4_7 0 594 (by decide +kernel))))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 2910 949) (Block.part data4_5 0 3611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2910 949 (by decide +kernel)) (Block.ok.part holds4_5 0 3611 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 2245 1614) (Block.part data4_4 0 2910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2245 1614 (by decide +kernel)) (Block.ok.part holds4_4 0 2910 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 1450 2409) (Block.part data4_3 0 2245))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1450 2409 (by decide +kernel)) (Block.ok.part holds4_3 0 2245 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 620 3239) (Block.part data4_2 0 1450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 620 3239 (by decide +kernel)) (Block.ok.part holds4_2 0 1450 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 620 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_15 3099 698) data3_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_15 3099 698 (by decide +kernel)) holds3_16)

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_14 2399 1398) (Block.part data3_15 0 3099))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 2399 1398 (by decide +kernel)) (Block.ok.part holds3_15 0 3099 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_13 1700 2098) (Block.part data3_14 0 2399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 1700 2098 (by decide +kernel)) (Block.ok.part holds3_14 0 2399 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_12 942 2855) (Block.part data3_13 0 1700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 942 2855 (by decide +kernel)) (Block.ok.part holds3_13 0 1700 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_11 223 3574) (Block.part data3_12 0 942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 223 3574 (by decide +kernel)) (Block.ok.part holds3_12 0 942 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_9 3228 569) (Block.add data3_10 (Block.part data3_11 0 223)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 3228 569 (by decide +kernel)) (Block.ok.add holds3_10 (Block.ok.part holds3_11 0 223 (by decide +kernel))))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_8 2361 1436) (Block.part data3_9 0 3228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 2361 1436 (by decide +kernel)) (Block.ok.part holds3_9 0 3228 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_7 1415 2382) (Block.part data3_8 0 2361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 1415 2382 (by decide +kernel)) (Block.ok.part holds3_8 0 2361 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_6 325 3473) (Block.part data3_7 0 1415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 325 3473 (by decide +kernel)) (Block.ok.part holds3_7 0 1415 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 3124 673) (Block.add data3_5 (Block.part data3_6 0 325)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3124 673 (by decide +kernel)) (Block.ok.add holds3_5 (Block.ok.part holds3_6 0 325 (by decide +kernel))))
