module

public import PeakReview.Proofs.Edge16S110S002.Part00006

/-! Terminal root 16. The kernel checks every transition on 162,199 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_11 3599 281) (Block.part data5_12 0 3733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 3599 281 (by decide +kernel)) (Block.ok.part holds5_12 0 3733 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_10 3368 512) (Block.part data5_11 0 3599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 3368 512 (by decide +kernel)) (Block.ok.part holds5_11 0 3599 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_9 3170 711) (Block.part data5_10 0 3368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 3170 711 (by decide +kernel)) (Block.ok.part holds5_10 0 3368 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_8 3101 779) (Block.part data5_9 0 3170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 3101 779 (by decide +kernel)) (Block.ok.part holds5_9 0 3170 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_7 3177 703) (Block.part data5_8 0 3101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 3177 703 (by decide +kernel)) (Block.ok.part holds5_8 0 3101 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_6 3213 667) (Block.part data5_7 0 3177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 3213 667 (by decide +kernel)) (Block.ok.part holds5_7 0 3177 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_5 3215 665) (Block.part data5_6 0 3213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3215 665 (by decide +kernel)) (Block.ok.part holds5_6 0 3213 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_4 3139 742) (Block.part data5_5 0 3215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3139 742 (by decide +kernel)) (Block.ok.part holds5_5 0 3215 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_3 3220 660) (Block.part data5_4 0 3139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3220 660 (by decide +kernel)) (Block.ok.part holds5_4 0 3139 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 3492 388) (Block.part data5_3 0 3220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3492 388 (by decide +kernel)) (Block.ok.part holds5_3 0 3220 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 3491 389) (Block.part data5_2 0 3492))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3491 389 (by decide +kernel)) (Block.ok.part holds5_2 0 3492 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 3550 330) (Block.part data5_1 0 3491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3550 330 (by decide +kernel)) (Block.ok.part holds5_1 0 3491 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 3550)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 3550 (by decide +kernel))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_12 3407 343) data4_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 3407 343 (by decide +kernel)) holds4_13)

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_11 3108 642) (Block.part data4_12 0 3407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 3108 642 (by decide +kernel)) (Block.ok.part holds4_12 0 3407 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_10 2767 982) (Block.part data4_11 0 3108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 2767 982 (by decide +kernel)) (Block.ok.part holds4_11 0 3108 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_9 2411 1339) (Block.part data4_10 0 2767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 2411 1339 (by decide +kernel)) (Block.ok.part holds4_10 0 2767 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_8 2127 1623) (Block.part data4_9 0 2411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2127 1623 (by decide +kernel)) (Block.ok.part holds4_9 0 2411 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_7 2105 1644) (Block.part data4_8 0 2127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2105 1644 (by decide +kernel)) (Block.ok.part holds4_8 0 2127 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_6 1860 1890) (Block.part data4_7 0 2105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1860 1890 (by decide +kernel)) (Block.ok.part holds4_7 0 2105 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_5 1427 2323) (Block.part data4_6 0 1860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 1427 2323 (by decide +kernel)) (Block.ok.part holds4_6 0 1860 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 994 2756) (Block.part data4_5 0 1427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 994 2756 (by decide +kernel)) (Block.ok.part holds4_5 0 1427 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 659 3090) (Block.part data4_4 0 994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 659 3090 (by decide +kernel)) (Block.ok.part holds4_4 0 994 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 306 3444) (Block.part data4_3 0 659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 306 3444 (by decide +kernel)) (Block.ok.part holds4_3 0 659 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 143 3607) (Block.part data4_2 0 306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 143 3607 (by decide +kernel)) (Block.ok.part holds4_2 0 306 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 143 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_11 3583 266) data3_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 3583 266 (by decide +kernel)) holds3_12)

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_10 3309 540) (Block.part data3_11 0 3583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 3309 540 (by decide +kernel)) (Block.ok.part holds3_11 0 3583 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_9 2893 956) (Block.part data3_10 0 3309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 2893 956 (by decide +kernel)) (Block.ok.part holds3_10 0 3309 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 2437 1412) (Block.part data3_9 0 2893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 2437 1412 (by decide +kernel)) (Block.ok.part holds3_9 0 2893 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 2096 1753) (Block.part data3_8 0 2437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 2096 1753 (by decide +kernel)) (Block.ok.part holds3_8 0 2437 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 1761 2088) (Block.part data3_7 0 2096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 1761 2088 (by decide +kernel)) (Block.ok.part holds3_7 0 2096 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 1356 2493) (Block.part data3_6 0 1761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1356 2493 (by decide +kernel)) (Block.ok.part holds3_6 0 1761 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 957 2892) (Block.part data3_5 0 1356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 957 2892 (by decide +kernel)) (Block.ok.part holds3_5 0 1356 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 648 3201) (Block.part data3_4 0 957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 648 3201 (by decide +kernel)) (Block.ok.part holds3_4 0 957 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 400 3449) (Block.part data3_3 0 648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 400 3449 (by decide +kernel)) (Block.ok.part holds3_3 0 648 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 180 3669) (Block.part data3_2 0 400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 180 3669 (by decide +kernel)) (Block.ok.part holds3_2 0 400 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 180 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.part data2_11 214 3787)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_11 214 3787 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_10 474 3527) (Block.part data2_11 0 214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 474 3527 (by decide +kernel)) (Block.ok.part holds2_11 0 214 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 720 3280) (Block.part data2_10 0 474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 720 3280 (by decide +kernel)) (Block.ok.part holds2_10 0 474 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 1168 2833) (Block.part data2_9 0 720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 1168 2833 (by decide +kernel)) (Block.ok.part holds2_9 0 720 (by decide +kernel)))
