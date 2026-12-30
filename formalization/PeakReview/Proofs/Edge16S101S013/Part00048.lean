module

public import PeakReview.Proofs.Edge16S101S013.Part00041

/-! Terminal root 16. The kernel checks every transition on 165,266 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 2646 1319) (Block.part data5_4 0 3515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2646 1319 (by decide +kernel)) (Block.ok.part holds5_4 0 3515 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 1724 2240) (Block.part data5_3 0 2646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1724 2240 (by decide +kernel)) (Block.ok.part holds5_3 0 2646 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 875 3090) (Block.part data5_2 0 1724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 875 3090 (by decide +kernel)) (Block.ok.part holds5_2 0 1724 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 875 (by decide +kernel)))

theorem holds3_19 : Block.ok 16 data3_19 :=
  Block.pass (b := (Block.add (Block.part data4_24 2643 1247) data4_25)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_24 2643 1247 (by decide +kernel)) holds4_25)

theorem holds3_18 : Block.ok 16 data3_18 :=
  Block.pass (b := (Block.add (Block.part data4_23 1369 2521) (Block.part data4_24 0 2643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_23 1369 2521 (by decide +kernel)) (Block.ok.part holds4_24 0 2643 (by decide +kernel)))

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.add (Block.part data4_22 207 3683) (Block.part data4_23 0 1369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_22 207 3683 (by decide +kernel)) (Block.ok.part holds4_23 0 1369 (by decide +kernel)))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_20 2805 1085) (Block.add data4_21 (Block.part data4_22 0 207)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_20 2805 1085 (by decide +kernel)) (Block.ok.add holds4_21 (Block.ok.part holds4_22 0 207 (by decide +kernel))))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_19 1493 2397) (Block.part data4_20 0 2805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_19 1493 2397 (by decide +kernel)) (Block.ok.part holds4_20 0 2805 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_18 222 3668) (Block.part data4_19 0 1493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 222 3668 (by decide +kernel)) (Block.ok.part holds4_19 0 1493 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_16 3060 830) (Block.add data4_17 (Block.part data4_18 0 222)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 3060 830 (by decide +kernel)) (Block.ok.add holds4_17 (Block.ok.part holds4_18 0 222 (by decide +kernel))))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_15 2027 1863) (Block.part data4_16 0 3060))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 2027 1863 (by decide +kernel)) (Block.ok.part holds4_16 0 3060 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_14 1236 2654) (Block.part data4_15 0 2027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 1236 2654 (by decide +kernel)) (Block.ok.part holds4_15 0 2027 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_13 308 3582) (Block.part data4_14 0 1236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 308 3582 (by decide +kernel)) (Block.ok.part holds4_14 0 1236 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_11 2849 1041) (Block.add data4_12 (Block.part data4_13 0 308)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 2849 1041 (by decide +kernel)) (Block.ok.add holds4_12 (Block.ok.part holds4_13 0 308 (by decide +kernel))))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_10 1571 2319) (Block.part data4_11 0 2849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 1571 2319 (by decide +kernel)) (Block.ok.part holds4_11 0 2849 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_9 209 3681) (Block.part data4_10 0 1571))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 209 3681 (by decide +kernel)) (Block.ok.part holds4_10 0 1571 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_7 2921 969) (Block.add data4_8 (Block.part data4_9 0 209)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2921 969 (by decide +kernel)) (Block.ok.add holds4_8 (Block.ok.part holds4_9 0 209 (by decide +kernel))))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_6 1865 2025) (Block.part data4_7 0 2921))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1865 2025 (by decide +kernel)) (Block.ok.part holds4_7 0 2921 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_5 888 3002) (Block.part data4_6 0 1865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 888 3002 (by decide +kernel)) (Block.ok.part holds4_6 0 1865 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 3520 370) (Block.add data4_4 (Block.part data4_5 0 888)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3520 370 (by decide +kernel)) (Block.ok.add holds4_4 (Block.ok.part holds4_5 0 888 (by decide +kernel))))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 2244 1646) (Block.part data4_3 0 3520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2244 1646 (by decide +kernel)) (Block.ok.part holds4_3 0 3520 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 1145 2745) (Block.part data4_2 0 2244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1145 2745 (by decide +kernel)) (Block.ok.part holds4_2 0 2244 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 1145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 1145 (by decide +kernel)))

theorem holds2_16 : Block.ok 16 data2_16 :=
  Block.pass (b := (Block.add (Block.part data3_18 3100 909) data3_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_18 3100 909 (by decide +kernel)) holds3_19)

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.add (Block.part data3_17 2468 1541) (Block.part data3_18 0 3100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_17 2468 1541 (by decide +kernel)) (Block.ok.part holds3_18 0 3100 (by decide +kernel)))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_16 1732 2277) (Block.part data3_17 0 2468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_16 1732 2277 (by decide +kernel)) (Block.ok.part holds3_17 0 2468 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_15 989 3020) (Block.part data3_16 0 1732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_15 989 3020 (by decide +kernel)) (Block.ok.part holds3_16 0 1732 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_14 182 3827) (Block.part data3_15 0 989))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 182 3827 (by decide +kernel)) (Block.ok.part holds3_15 0 989 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_12 3456 553) (Block.add data3_13 (Block.part data3_14 0 182)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 3456 553 (by decide +kernel)) (Block.ok.add holds3_13 (Block.ok.part holds3_14 0 182 (by decide +kernel))))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_11 2720 1289) (Block.part data3_12 0 3456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 2720 1289 (by decide +kernel)) (Block.ok.part holds3_12 0 3456 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_10 2073 1936) (Block.part data3_11 0 2720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 2073 1936 (by decide +kernel)) (Block.ok.part holds3_11 0 2720 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_9 1417 2592) (Block.part data3_10 0 2073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 1417 2592 (by decide +kernel)) (Block.ok.part holds3_10 0 2073 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_8 708 3301) (Block.part data3_9 0 1417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 708 3301 (by decide +kernel)) (Block.ok.part holds3_9 0 1417 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 3886 123) (Block.add data3_7 (Block.part data3_8 0 708)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 3886 123 (by decide +kernel)) (Block.ok.add holds3_7 (Block.ok.part holds3_8 0 708 (by decide +kernel))))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 3269 740) (Block.part data3_6 0 3886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3269 740 (by decide +kernel)) (Block.ok.part holds3_6 0 3886 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 2562 1447) (Block.part data3_5 0 3269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2562 1447 (by decide +kernel)) (Block.ok.part holds3_5 0 3269 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 1845 2164) (Block.part data3_4 0 2562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1845 2164 (by decide +kernel)) (Block.ok.part holds3_4 0 2562 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 1213 2796) (Block.part data3_3 0 1845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1213 2796 (by decide +kernel)) (Block.ok.part holds3_3 0 1845 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 572 3437) (Block.part data3_2 0 1213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 572 3437 (by decide +kernel)) (Block.ok.part holds3_2 0 1213 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 572))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 572 (by decide +kernel)))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_15 3220 639) data2_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_15 3220 639 (by decide +kernel)) holds2_16)
