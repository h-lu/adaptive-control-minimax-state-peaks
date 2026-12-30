module

public import PeakReview.Proofs.Edge20S014S004.Part00006

/-! Terminal root 20. The kernel checks every transition on 161,881 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 358 3400) (Block.part data7_4 0 485))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 358 3400 (by decide +kernel)) (Block.ok.part holds7_4 0 485 (by decide +kernel)))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 428 3330) (Block.part data7_3 0 358))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 428 3330 (by decide +kernel)) (Block.ok.part holds7_3 0 358 (by decide +kernel)))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 423 3335) (Block.part data7_2 0 428))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 423 3335 (by decide +kernel)) (Block.ok.part holds7_2 0 428 (by decide +kernel)))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 423))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 423 (by decide +kernel)))

theorem holds5_10 : Block.ok 20 data5_10 :=
  Block.pass (b := (Block.part data6_10 1081 2702)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_10 1081 2702 (by decide +kernel))

theorem holds5_9 : Block.ok 20 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_9 1486 2297) (Block.part data6_10 0 1081))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 1486 2297 (by decide +kernel)) (Block.ok.part holds6_10 0 1081 (by decide +kernel)))

theorem holds5_8 : Block.ok 20 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_8 1761 2021) (Block.part data6_9 0 1486))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 1761 2021 (by decide +kernel)) (Block.ok.part holds6_9 0 1486 (by decide +kernel)))

theorem holds5_7 : Block.ok 20 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_7 1749 2034) (Block.part data6_8 0 1761))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 1749 2034 (by decide +kernel)) (Block.ok.part holds6_8 0 1761 (by decide +kernel)))

theorem holds5_6 : Block.ok 20 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 1351 2431) (Block.part data6_7 0 1749))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 1351 2431 (by decide +kernel)) (Block.ok.part holds6_7 0 1749 (by decide +kernel)))

theorem holds5_5 : Block.ok 20 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 1013 2770) (Block.part data6_6 0 1351))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 1013 2770 (by decide +kernel)) (Block.ok.part holds6_6 0 1351 (by decide +kernel)))

theorem holds5_4 : Block.ok 20 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 717 3065) (Block.part data6_5 0 1013))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 717 3065 (by decide +kernel)) (Block.ok.part holds6_5 0 1013 (by decide +kernel)))

theorem holds5_3 : Block.ok 20 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 380 3403) (Block.part data6_4 0 717))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 380 3403 (by decide +kernel)) (Block.ok.part holds6_4 0 717 (by decide +kernel)))

theorem holds5_2 : Block.ok 20 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 255 3527) (Block.part data6_3 0 380))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 255 3527 (by decide +kernel)) (Block.ok.part holds6_3 0 380 (by decide +kernel)))

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 155 3628) (Block.part data6_2 0 255))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 155 3628 (by decide +kernel)) (Block.ok.part holds6_2 0 255 (by decide +kernel)))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 155))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 155 (by decide +kernel)))

theorem holds4_9 : Block.ok 20 data4_9 :=
  Block.pass (b := (Block.part data5_10 297 3374)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_10 297 3374 (by decide +kernel))

theorem holds4_8 : Block.ok 20 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 309 3361) (Block.part data5_10 0 297))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 309 3361 (by decide +kernel)) (Block.ok.part holds5_10 0 297 (by decide +kernel)))

theorem holds4_7 : Block.ok 20 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 108 3562) (Block.part data5_9 0 309))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 108 3562 (by decide +kernel)) (Block.ok.part holds5_9 0 309 (by decide +kernel)))

theorem holds4_6 : Block.ok 20 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_6 3499 171) (Block.add data5_7 (Block.part data5_8 0 108)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 3499 171 (by decide +kernel)) (Block.ok.add holds5_7 (Block.ok.part holds5_8 0 108 (by decide +kernel))))

theorem holds4_5 : Block.ok 20 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_5 2942 728) (Block.part data5_6 0 3499))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 2942 728 (by decide +kernel)) (Block.ok.part holds5_6 0 3499 (by decide +kernel)))

theorem holds4_4 : Block.ok 20 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 2293 1377) (Block.part data5_5 0 2942))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2293 1377 (by decide +kernel)) (Block.ok.part holds5_5 0 2942 (by decide +kernel)))

theorem holds4_3 : Block.ok 20 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 1520 2150) (Block.part data5_4 0 2293))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1520 2150 (by decide +kernel)) (Block.ok.part holds5_4 0 2293 (by decide +kernel)))

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 940 2730) (Block.part data5_3 0 1520))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 940 2730 (by decide +kernel)) (Block.ok.part holds5_3 0 1520 (by decide +kernel)))

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 515 3155) (Block.part data5_2 0 940))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 515 3155 (by decide +kernel)) (Block.ok.part holds5_2 0 940 (by decide +kernel)))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 515))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 515 (by decide +kernel)))

theorem holds3_9 : Block.ok 20 data3_9 :=
  Block.pass (b := (Block.part data4_9 274 3728)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_9 274 3728 (by decide +kernel))

theorem holds3_8 : Block.ok 20 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_8 504 3497) (Block.part data4_9 0 274))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 504 3497 (by decide +kernel)) (Block.ok.part holds4_9 0 274 (by decide +kernel)))

theorem holds3_7 : Block.ok 20 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_7 829 3172) (Block.part data4_8 0 504))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 829 3172 (by decide +kernel)) (Block.ok.part holds4_8 0 504 (by decide +kernel)))

theorem holds3_6 : Block.ok 20 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_6 1263 2739) (Block.part data4_7 0 829))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1263 2739 (by decide +kernel)) (Block.ok.part holds4_7 0 829 (by decide +kernel)))

theorem holds3_5 : Block.ok 20 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_5 1292 2709) (Block.part data4_6 0 1263))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 1292 2709 (by decide +kernel)) (Block.ok.part holds4_6 0 1263 (by decide +kernel)))

theorem holds3_4 : Block.ok 20 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 1173 2828) (Block.part data4_5 0 1292))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 1173 2828 (by decide +kernel)) (Block.ok.part holds4_5 0 1292 (by decide +kernel)))

theorem holds3_3 : Block.ok 20 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 787 3215) (Block.part data4_4 0 1173))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 787 3215 (by decide +kernel)) (Block.ok.part holds4_4 0 1173 (by decide +kernel)))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 332 3669) (Block.part data4_3 0 787))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 332 3669 (by decide +kernel)) (Block.ok.part holds4_3 0 787 (by decide +kernel)))

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 232 3769) (Block.part data4_2 0 332))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 232 3769 (by decide +kernel)) (Block.ok.part holds4_2 0 332 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 232))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 232 (by decide +kernel)))

theorem holds2_10 : Block.ok 20 data2_10 :=
  Block.pass (b := (Block.part data3_9 611 3420)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_9 611 3420 (by decide +kernel))

theorem holds2_9 : Block.ok 20 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_8 1564 2466) (Block.part data3_9 0 611))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 1564 2466 (by decide +kernel)) (Block.ok.part holds3_9 0 611 (by decide +kernel)))

theorem holds2_8 : Block.ok 20 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_7 2152 1878) (Block.part data3_8 0 1564))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 2152 1878 (by decide +kernel)) (Block.ok.part holds3_8 0 1564 (by decide +kernel)))

theorem holds2_7 : Block.ok 20 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 2803 1227) (Block.part data3_7 0 2152))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2803 1227 (by decide +kernel)) (Block.ok.part holds3_7 0 2152 (by decide +kernel)))

theorem holds2_6 : Block.ok 20 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 3378 652) (Block.part data3_6 0 2803))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3378 652 (by decide +kernel)) (Block.ok.part holds3_6 0 2803 (by decide +kernel)))

theorem holds2_5 : Block.ok 20 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 3725 305) (Block.part data3_5 0 3378))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3725 305 (by decide +kernel)) (Block.ok.part holds3_5 0 3378 (by decide +kernel)))

theorem holds2_4 : Block.ok 20 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 3974 56) (Block.part data3_4 0 3725))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3974 56 (by decide +kernel)) (Block.ok.part holds3_4 0 3725 (by decide +kernel)))
