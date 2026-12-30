module

public import PeakReview.Proofs.Edge16S101S006.Part00027

/-! Terminal root 16. The kernel checks every transition on 165,571 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 2991 1028) (Block.part data6_5 0 3842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2991 1028 (by decide +kernel)) (Block.ok.part holds6_5 0 3842 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 2169 1850) (Block.part data6_4 0 2991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2169 1850 (by decide +kernel)) (Block.ok.part holds6_4 0 2991 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 1437 2581) (Block.part data6_3 0 2169))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1437 2581 (by decide +kernel)) (Block.ok.part holds6_3 0 2169 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 777 3242) (Block.part data6_2 0 1437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 777 3242 (by decide +kernel)) (Block.ok.part holds6_2 0 1437 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 777 (by decide +kernel)))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_21 3034 954) data5_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 3034 954 (by decide +kernel)) holds5_22)

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_20 2152 1836) (Block.part data5_21 0 3034))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 2152 1836 (by decide +kernel)) (Block.ok.part holds5_21 0 3034 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_19 1344 2645) (Block.part data5_20 0 2152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 1344 2645 (by decide +kernel)) (Block.ok.part holds5_20 0 2152 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_18 425 3563) (Block.part data5_19 0 1344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 425 3563 (by decide +kernel)) (Block.ok.part holds5_19 0 1344 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_16 3440 549) (Block.add data5_17 (Block.part data5_18 0 425)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 3440 549 (by decide +kernel)) (Block.ok.add holds5_17 (Block.ok.part holds5_18 0 425 (by decide +kernel))))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_15 2587 1401) (Block.part data5_16 0 3440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 2587 1401 (by decide +kernel)) (Block.ok.part holds5_16 0 3440 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_14 1819 2169) (Block.part data5_15 0 2587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 1819 2169 (by decide +kernel)) (Block.ok.part holds5_15 0 2587 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_13 988 3001) (Block.part data5_14 0 1819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 988 3001 (by decide +kernel)) (Block.ok.part holds5_14 0 1819 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_12 170 3818) (Block.part data5_13 0 988))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 170 3818 (by decide +kernel)) (Block.ok.part holds5_13 0 988 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_10 3304 684) (Block.add data5_11 (Block.part data5_12 0 170)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 3304 684 (by decide +kernel)) (Block.ok.add holds5_11 (Block.ok.part holds5_12 0 170 (by decide +kernel))))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 2306 1683) (Block.part data5_10 0 3304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 2306 1683 (by decide +kernel)) (Block.ok.part holds5_10 0 3304 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 1374 2614) (Block.part data5_9 0 2306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 1374 2614 (by decide +kernel)) (Block.ok.part holds5_9 0 2306 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 474 3514) (Block.part data5_8 0 1374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 474 3514 (by decide +kernel)) (Block.ok.part holds5_8 0 1374 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_5 3890 98) (Block.add data5_6 (Block.part data5_7 0 474)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3890 98 (by decide +kernel)) (Block.ok.add holds5_6 (Block.ok.part holds5_7 0 474 (by decide +kernel))))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 3332 656) (Block.part data5_5 0 3890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3332 656 (by decide +kernel)) (Block.ok.part holds5_5 0 3890 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 2448 1541) (Block.part data5_4 0 3332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2448 1541 (by decide +kernel)) (Block.ok.part holds5_4 0 3332 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 1645 2343) (Block.part data5_3 0 2448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1645 2343 (by decide +kernel)) (Block.ok.part holds5_3 0 2448 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 886 3102) (Block.part data5_2 0 1645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 886 3102 (by decide +kernel)) (Block.ok.part holds5_2 0 1645 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 886 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_17 3038 846) data4_18)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 3038 846 (by decide +kernel)) holds4_18)

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_16 2383 1502) (Block.part data4_17 0 3038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 2383 1502 (by decide +kernel)) (Block.ok.part holds4_17 0 3038 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_15 1686 2198) (Block.part data4_16 0 2383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 1686 2198 (by decide +kernel)) (Block.ok.part holds4_16 0 2383 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_14 1087 2798) (Block.part data4_15 0 1686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 1087 2798 (by decide +kernel)) (Block.ok.part holds4_15 0 1686 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_13 416 3468) (Block.part data4_14 0 1087))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 416 3468 (by decide +kernel)) (Block.ok.part holds4_14 0 1087 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_11 3499 385) (Block.add data4_12 (Block.part data4_13 0 416)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 3499 385 (by decide +kernel)) (Block.ok.add holds4_12 (Block.ok.part holds4_13 0 416 (by decide +kernel))))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_10 2708 1177) (Block.part data4_11 0 3499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 2708 1177 (by decide +kernel)) (Block.ok.part holds4_11 0 3499 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_9 1966 1918) (Block.part data4_10 0 2708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 1966 1918 (by decide +kernel)) (Block.ok.part holds4_10 0 2708 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 1177 2708) (Block.part data4_9 0 1966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 1177 2708 (by decide +kernel)) (Block.ok.part holds4_9 0 1966 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_7 348 3536) (Block.part data4_8 0 1177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 348 3536 (by decide +kernel)) (Block.ok.part holds4_8 0 1177 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_5 3565 319) (Block.add data4_6 (Block.part data4_7 0 348)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3565 319 (by decide +kernel)) (Block.ok.add holds4_6 (Block.ok.part holds4_7 0 348 (by decide +kernel))))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 2837 1048) (Block.part data4_5 0 3565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2837 1048 (by decide +kernel)) (Block.ok.part holds4_5 0 3565 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 2299 1585) (Block.part data4_4 0 2837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2299 1585 (by decide +kernel)) (Block.ok.part holds4_4 0 2837 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 1561 2324) (Block.part data4_3 0 2299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1561 2324 (by decide +kernel)) (Block.ok.part holds4_3 0 2299 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 784 3100) (Block.part data4_2 0 1561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 784 3100 (by decide +kernel)) (Block.ok.part holds4_2 0 1561 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 784 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_14 3477 510) data3_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 3477 510 (by decide +kernel)) holds3_15)

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_13 2922 1065) (Block.part data3_14 0 3477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 2922 1065 (by decide +kernel)) (Block.ok.part holds3_14 0 3477 (by decide +kernel)))
