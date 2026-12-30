module

public import PeakReview.Proofs.Edge16S110S011.Part00034

/-! Terminal root 16. The kernel checks every transition on 167,328 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_10 104 3827) (Block.part data6_11 0 1092))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 104 3827 (by decide +kernel)) (Block.ok.part holds6_11 0 1092 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_8 2968 963) (Block.add data6_9 (Block.part data6_10 0 104)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 2968 963 (by decide +kernel)) (Block.ok.add holds6_9 (Block.ok.part holds6_10 0 104 (by decide +kernel))))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_7 1894 2037) (Block.part data6_8 0 2968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 1894 2037 (by decide +kernel)) (Block.ok.part holds6_8 0 2968 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_6 866 3064) (Block.part data6_7 0 1894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 866 3064 (by decide +kernel)) (Block.ok.part holds6_7 0 1894 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 3825 106) (Block.add data6_5 (Block.part data6_6 0 866)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3825 106 (by decide +kernel)) (Block.ok.add holds6_5 (Block.ok.part holds6_6 0 866 (by decide +kernel))))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 2751 1180) (Block.part data6_4 0 3825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2751 1180 (by decide +kernel)) (Block.ok.part holds6_4 0 3825 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 1746 2185) (Block.part data6_3 0 2751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1746 2185 (by decide +kernel)) (Block.ok.part holds6_3 0 2751 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 879 3052) (Block.part data6_2 0 1746))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 879 3052 (by decide +kernel)) (Block.ok.part holds6_2 0 1746 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 879 (by decide +kernel)))

theorem holds4_21 : Block.ok 16 data4_21 :=
  Block.pass (b := (Block.add (Block.part data5_27 2647 1270) data5_28)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_27 2647 1270 (by decide +kernel)) holds5_28)

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_26 1412 2505) (Block.part data5_27 0 2647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_26 1412 2505 (by decide +kernel)) (Block.ok.part holds5_27 0 2647 (by decide +kernel)))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_25 278 3638) (Block.part data5_26 0 1412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_25 278 3638 (by decide +kernel)) (Block.ok.part holds5_26 0 1412 (by decide +kernel)))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_23 2935 982) (Block.add data5_24 (Block.part data5_25 0 278)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_23 2935 982 (by decide +kernel)) (Block.ok.add holds5_24 (Block.ok.part holds5_25 0 278 (by decide +kernel))))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_22 1480 2436) (Block.part data5_23 0 2935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_22 1480 2436 (by decide +kernel)) (Block.ok.part holds5_23 0 2935 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_21 11 3906) (Block.part data5_22 0 1480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 11 3906 (by decide +kernel)) (Block.ok.part holds5_22 0 1480 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_19 2616 1300) (Block.add data5_20 (Block.part data5_21 0 11)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 2616 1300 (by decide +kernel)) (Block.ok.add holds5_20 (Block.ok.part holds5_21 0 11 (by decide +kernel))))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_18 1411 2506) (Block.part data5_19 0 2616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 1411 2506 (by decide +kernel)) (Block.ok.part holds5_19 0 2616 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_17 248 3669) (Block.part data5_18 0 1411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 248 3669 (by decide +kernel)) (Block.ok.part holds5_18 0 1411 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_15 2808 1109) (Block.add data5_16 (Block.part data5_17 0 248)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 2808 1109 (by decide +kernel)) (Block.ok.add holds5_16 (Block.ok.part holds5_17 0 248 (by decide +kernel))))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_14 1321 2596) (Block.part data5_15 0 2808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 1321 2596 (by decide +kernel)) (Block.ok.part holds5_15 0 2808 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_13 141 3776) (Block.part data5_14 0 1321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 141 3776 (by decide +kernel)) (Block.ok.part holds5_14 0 1321 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_11 3026 891) (Block.add data5_12 (Block.part data5_13 0 141)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 3026 891 (by decide +kernel)) (Block.ok.add holds5_12 (Block.ok.part holds5_13 0 141 (by decide +kernel))))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_10 1891 2026) (Block.part data5_11 0 3026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 1891 2026 (by decide +kernel)) (Block.ok.part holds5_11 0 3026 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_9 563 3353) (Block.part data5_10 0 1891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 563 3353 (by decide +kernel)) (Block.ok.part holds5_10 0 1891 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 3220 697) (Block.add data5_8 (Block.part data5_9 0 563)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 3220 697 (by decide +kernel)) (Block.ok.add holds5_8 (Block.ok.part holds5_9 0 563 (by decide +kernel))))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_6 1943 1973) (Block.part data5_7 0 3220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1943 1973 (by decide +kernel)) (Block.ok.part holds5_7 0 3220 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_5 904 3013) (Block.part data5_6 0 1943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 904 3013 (by decide +kernel)) (Block.ok.part holds5_6 0 1943 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 3790 126) (Block.add data5_4 (Block.part data5_5 0 904)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3790 126 (by decide +kernel)) (Block.ok.add holds5_4 (Block.ok.part holds5_5 0 904 (by decide +kernel))))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 2602 1315) (Block.part data5_3 0 3790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2602 1315 (by decide +kernel)) (Block.ok.part holds5_3 0 3790 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 1339 2578) (Block.part data5_2 0 2602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1339 2578 (by decide +kernel)) (Block.ok.part holds5_2 0 2602 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 1339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 1339 (by decide +kernel)))

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.add (Block.part data4_20 3341 668) data4_21)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_20 3341 668 (by decide +kernel)) holds4_21)

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_19 2700 1309) (Block.part data4_20 0 3341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_19 2700 1309 (by decide +kernel)) (Block.ok.part holds4_20 0 3341 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_18 1956 2053) (Block.part data4_19 0 2700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 1956 2053 (by decide +kernel)) (Block.ok.part holds4_19 0 2700 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_17 1206 2803) (Block.part data4_18 0 1956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 1206 2803 (by decide +kernel)) (Block.ok.part holds4_18 0 1956 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_16 268 3740) (Block.part data4_17 0 1206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 268 3740 (by decide +kernel)) (Block.ok.part holds4_17 0 1206 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_14 3325 684) (Block.add data4_15 (Block.part data4_16 0 268)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 3325 684 (by decide +kernel)) (Block.ok.add holds4_15 (Block.ok.part holds4_16 0 268 (by decide +kernel))))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_13 2236 1773) (Block.part data4_14 0 3325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 2236 1773 (by decide +kernel)) (Block.ok.part holds4_14 0 3325 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_12 1138 2871) (Block.part data4_13 0 2236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 1138 2871 (by decide +kernel)) (Block.ok.part holds4_13 0 2236 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_11 171 3837) (Block.part data4_12 0 1138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 171 3837 (by decide +kernel)) (Block.ok.part holds4_12 0 1138 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_9 3350 659) (Block.add data4_10 (Block.part data4_11 0 171)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 3350 659 (by decide +kernel)) (Block.ok.add holds4_10 (Block.ok.part holds4_11 0 171 (by decide +kernel))))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 2386 1623) (Block.part data4_9 0 3350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2386 1623 (by decide +kernel)) (Block.ok.part holds4_9 0 3350 (by decide +kernel)))
