module

public import PeakReview.Proofs.Edge16S107S008.Part00020

/-! Terminal root 16. The kernel checks every transition on 164,081 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_14 1491 2496) (Block.part data5_15 0 2289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 1491 2496 (by decide +kernel)) (Block.ok.part holds5_15 0 2289 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_13 751 3237) (Block.part data5_14 0 1491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 751 3237 (by decide +kernel)) (Block.ok.part holds5_14 0 1491 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_11 3894 94) (Block.add data5_12 (Block.part data5_13 0 751)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 3894 94 (by decide +kernel)) (Block.ok.add holds5_12 (Block.ok.part holds5_13 0 751 (by decide +kernel))))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_10 3143 845) (Block.part data5_11 0 3894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 3143 845 (by decide +kernel)) (Block.ok.part holds5_11 0 3894 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 2594 1393) (Block.part data5_10 0 3143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 2594 1393 (by decide +kernel)) (Block.ok.part holds5_10 0 3143 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 1936 2052) (Block.part data5_9 0 2594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 1936 2052 (by decide +kernel)) (Block.ok.part holds5_9 0 2594 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 1341 2646) (Block.part data5_8 0 1936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 1341 2646 (by decide +kernel)) (Block.ok.part holds5_8 0 1936 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_6 439 3549) (Block.part data5_7 0 1341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 439 3549 (by decide +kernel)) (Block.ok.part holds5_7 0 1341 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 3582 405) (Block.add data5_5 (Block.part data5_6 0 439)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3582 405 (by decide +kernel)) (Block.ok.add holds5_5 (Block.ok.part holds5_6 0 439 (by decide +kernel))))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 2613 1375) (Block.part data5_4 0 3582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2613 1375 (by decide +kernel)) (Block.ok.part holds5_4 0 3582 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 1740 2247) (Block.part data5_3 0 2613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1740 2247 (by decide +kernel)) (Block.ok.part holds5_3 0 2613 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 839 3149) (Block.part data5_2 0 1740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 839 3149 (by decide +kernel)) (Block.ok.part holds5_2 0 1740 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 839 (by decide +kernel)))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_18 2952 935) data4_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 2952 935 (by decide +kernel)) holds4_19)

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_17 2172 1716) (Block.part data4_18 0 2952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 2172 1716 (by decide +kernel)) (Block.ok.part holds4_18 0 2952 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_16 1724 2163) (Block.part data4_17 0 2172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 1724 2163 (by decide +kernel)) (Block.ok.part holds4_17 0 2172 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_15 978 2910) (Block.part data4_16 0 1724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 978 2910 (by decide +kernel)) (Block.ok.part holds4_16 0 1724 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_14 181 3706) (Block.part data4_15 0 978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 181 3706 (by decide +kernel)) (Block.ok.part holds4_15 0 978 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_12 3485 402) (Block.add data4_13 (Block.part data4_14 0 181)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 3485 402 (by decide +kernel)) (Block.ok.add holds4_13 (Block.ok.part holds4_14 0 181 (by decide +kernel))))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_11 2950 938) (Block.part data4_12 0 3485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 2950 938 (by decide +kernel)) (Block.ok.part holds4_12 0 3485 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_10 2397 1490) (Block.part data4_11 0 2950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 2397 1490 (by decide +kernel)) (Block.ok.part holds4_11 0 2950 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_9 1798 2090) (Block.part data4_10 0 2397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 1798 2090 (by decide +kernel)) (Block.ok.part holds4_10 0 2397 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 1047 2840) (Block.part data4_9 0 1798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 1047 2840 (by decide +kernel)) (Block.ok.part holds4_9 0 1798 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_7 499 3389) (Block.part data4_8 0 1047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 499 3389 (by decide +kernel)) (Block.ok.part holds4_8 0 1047 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_5 3812 76) (Block.add data4_6 (Block.part data4_7 0 499)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3812 76 (by decide +kernel)) (Block.ok.add holds4_6 (Block.ok.part holds4_7 0 499 (by decide +kernel))))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 3149 738) (Block.part data4_5 0 3812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3149 738 (by decide +kernel)) (Block.ok.part holds4_5 0 3812 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 2415 1473) (Block.part data4_4 0 3149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2415 1473 (by decide +kernel)) (Block.ok.part holds4_4 0 3149 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 1585 2302) (Block.part data4_3 0 2415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1585 2302 (by decide +kernel)) (Block.ok.part holds4_3 0 2415 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 781 3107) (Block.part data4_2 0 1585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 781 3107 (by decide +kernel)) (Block.ok.part holds4_2 0 1585 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 781 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_15 3043 823) data3_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_15 3043 823 (by decide +kernel)) holds3_16)

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_14 2214 1652) (Block.part data3_15 0 3043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 2214 1652 (by decide +kernel)) (Block.ok.part holds3_15 0 3043 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_13 1435 2431) (Block.part data3_14 0 2214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 1435 2431 (by decide +kernel)) (Block.ok.part holds3_14 0 2214 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_12 734 3132) (Block.part data3_13 0 1435))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 734 3132 (by decide +kernel)) (Block.ok.part holds3_13 0 1435 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_10 3852 14) (Block.add data3_11 (Block.part data3_12 0 734)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 3852 14 (by decide +kernel)) (Block.ok.add holds3_11 (Block.ok.part holds3_12 0 734 (by decide +kernel))))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_9 3074 792) (Block.part data3_10 0 3852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 3074 792 (by decide +kernel)) (Block.ok.part holds3_10 0 3852 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_8 2205 1661) (Block.part data3_9 0 3074))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 2205 1661 (by decide +kernel)) (Block.ok.part holds3_9 0 3074 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_7 1336 2530) (Block.part data3_8 0 2205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 1336 2530 (by decide +kernel)) (Block.ok.part holds3_8 0 2205 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_6 564 3302) (Block.part data3_7 0 1336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 564 3302 (by decide +kernel)) (Block.ok.part holds3_7 0 1336 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 3573 293) (Block.add data3_5 (Block.part data3_6 0 564)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3573 293 (by decide +kernel)) (Block.ok.add holds3_5 (Block.ok.part holds3_6 0 564 (by decide +kernel))))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 2616 1250) (Block.part data3_4 0 3573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2616 1250 (by decide +kernel)) (Block.ok.part holds3_4 0 3573 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 1762 2104) (Block.part data3_3 0 2616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1762 2104 (by decide +kernel)) (Block.ok.part holds3_3 0 2616 (by decide +kernel)))
