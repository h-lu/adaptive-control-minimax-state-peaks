module

public import PeakReview.Proofs.Edge16S101S012.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,494 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_26 : Block.ok 16 data5_26 :=
  Block.pass (b := (Block.add (Block.part data6_28 2755 1174) (Block.part data6_29 0 3409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_28 2755 1174 (by decide +kernel)) (Block.ok.part holds6_29 0 3409 (by decide +kernel)))

theorem holds5_25 : Block.ok 16 data5_25 :=
  Block.pass (b := (Block.add (Block.part data6_27 2262 1668) (Block.part data6_28 0 2755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_27 2262 1668 (by decide +kernel)) (Block.ok.part holds6_28 0 2755 (by decide +kernel)))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_26 1854 2075) (Block.part data6_27 0 2262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_26 1854 2075 (by decide +kernel)) (Block.ok.part holds6_27 0 2262 (by decide +kernel)))

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_25 1290 2640) (Block.part data6_26 0 1854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 1290 2640 (by decide +kernel)) (Block.ok.part holds6_26 0 1854 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_24 780 3150) (Block.part data6_25 0 1290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 780 3150 (by decide +kernel)) (Block.ok.part holds6_25 0 1290 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_23 311 3618) (Block.part data6_24 0 780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 311 3618 (by decide +kernel)) (Block.ok.part holds6_24 0 780 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_21 3914 15) (Block.add data6_22 (Block.part data6_23 0 311)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 3914 15 (by decide +kernel)) (Block.ok.add holds6_22 (Block.ok.part holds6_23 0 311 (by decide +kernel))))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_20 3495 435) (Block.part data6_21 0 3914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 3495 435 (by decide +kernel)) (Block.ok.part holds6_21 0 3914 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_19 3052 877) (Block.part data6_20 0 3495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 3052 877 (by decide +kernel)) (Block.ok.part holds6_20 0 3495 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_18 2780 1150) (Block.part data6_19 0 3052))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 2780 1150 (by decide +kernel)) (Block.ok.part holds6_19 0 3052 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_17 2548 1382) (Block.part data6_18 0 2780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 2548 1382 (by decide +kernel)) (Block.ok.part holds6_18 0 2780 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_16 2250 1679) (Block.part data6_17 0 2548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 2250 1679 (by decide +kernel)) (Block.ok.part holds6_17 0 2548 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_15 1883 2047) (Block.part data6_16 0 2250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 1883 2047 (by decide +kernel)) (Block.ok.part holds6_16 0 2250 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_14 1499 2430) (Block.part data6_15 0 1883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 1499 2430 (by decide +kernel)) (Block.ok.part holds6_15 0 1883 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_13 947 2983) (Block.part data6_14 0 1499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 947 2983 (by decide +kernel)) (Block.ok.part holds6_14 0 1499 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_12 394 3536) (Block.part data6_13 0 947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 394 3536 (by decide +kernel)) (Block.ok.part holds6_13 0 947 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_10 3858 72) (Block.add data6_11 (Block.part data6_12 0 394)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 3858 72 (by decide +kernel)) (Block.ok.add holds6_11 (Block.ok.part holds6_12 0 394 (by decide +kernel))))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_9 3349 580) (Block.part data6_10 0 3858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 3349 580 (by decide +kernel)) (Block.ok.part holds6_10 0 3858 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_8 2896 1034) (Block.part data6_9 0 3349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 2896 1034 (by decide +kernel)) (Block.ok.part holds6_9 0 3349 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_7 2388 1541) (Block.part data6_8 0 2896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 2388 1541 (by decide +kernel)) (Block.ok.part holds6_8 0 2896 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 2038 1892) (Block.part data6_7 0 2388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2038 1892 (by decide +kernel)) (Block.ok.part holds6_7 0 2388 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 1731 2199) (Block.part data6_6 0 2038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 1731 2199 (by decide +kernel)) (Block.ok.part holds6_6 0 2038 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 1428 2501) (Block.part data6_5 0 1731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 1428 2501 (by decide +kernel)) (Block.ok.part holds6_5 0 1731 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 1041 2889) (Block.part data6_4 0 1428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 1041 2889 (by decide +kernel)) (Block.ok.part holds6_4 0 1428 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 662 3267) (Block.part data6_3 0 1041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 662 3267 (by decide +kernel)) (Block.ok.part holds6_3 0 1041 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 322 3608) (Block.part data6_2 0 662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 322 3608 (by decide +kernel)) (Block.ok.part holds6_2 0 662 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 322 (by decide +kernel)))

theorem holds4_22 : Block.ok 16 data4_22 :=
  Block.pass (b := (Block.add (Block.part data5_26 2896 1081) data5_27)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_26 2896 1081 (by decide +kernel)) holds5_27)

theorem holds4_21 : Block.ok 16 data4_21 :=
  Block.pass (b := (Block.add (Block.part data5_25 1880 2097) (Block.part data5_26 0 2896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_25 1880 2097 (by decide +kernel)) (Block.ok.part holds5_26 0 2896 (by decide +kernel)))

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_24 925 3052) (Block.part data5_25 0 1880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_24 925 3052 (by decide +kernel)) (Block.ok.part holds5_25 0 1880 (by decide +kernel)))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_22 3852 125) (Block.add data5_23 (Block.part data5_24 0 925)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_22 3852 125 (by decide +kernel)) (Block.ok.add holds5_23 (Block.ok.part holds5_24 0 925 (by decide +kernel))))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_21 2828 1149) (Block.part data5_22 0 3852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 2828 1149 (by decide +kernel)) (Block.ok.part holds5_22 0 3852 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_20 2004 1973) (Block.part data5_21 0 2828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 2004 1973 (by decide +kernel)) (Block.ok.part holds5_21 0 2828 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_19 1324 2653) (Block.part data5_20 0 2004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 1324 2653 (by decide +kernel)) (Block.ok.part holds5_20 0 2004 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_18 431 3546) (Block.part data5_19 0 1324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 431 3546 (by decide +kernel)) (Block.ok.part holds5_19 0 1324 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_16 3637 340) (Block.add data5_17 (Block.part data5_18 0 431)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 3637 340 (by decide +kernel)) (Block.ok.add holds5_17 (Block.ok.part holds5_18 0 431 (by decide +kernel))))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_15 2844 1133) (Block.part data5_16 0 3637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 2844 1133 (by decide +kernel)) (Block.ok.part holds5_16 0 3637 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_14 1939 2037) (Block.part data5_15 0 2844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 1939 2037 (by decide +kernel)) (Block.ok.part holds5_15 0 2844 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_13 883 3094) (Block.part data5_14 0 1939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 883 3094 (by decide +kernel)) (Block.ok.part holds5_14 0 1939 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_11 3927 50) (Block.add data5_12 (Block.part data5_13 0 883)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 3927 50 (by decide +kernel)) (Block.ok.add holds5_12 (Block.ok.part holds5_13 0 883 (by decide +kernel))))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_10 2890 1087) (Block.part data5_11 0 3927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 2890 1087 (by decide +kernel)) (Block.ok.part holds5_11 0 3927 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 1855 2122) (Block.part data5_10 0 2890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 1855 2122 (by decide +kernel)) (Block.ok.part holds5_10 0 2890 (by decide +kernel)))
