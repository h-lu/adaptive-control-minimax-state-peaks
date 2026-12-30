module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S026S001.Data

/-! Terminal root 16. The kernel checks every transition on 155,520 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 886 1382)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 886 1382 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 886)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 886 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_1 1511 2050)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1511 2050 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_0 3321 239) (Block.part data4_1 0 1511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3321 239 (by decide +kernel)) (Block.ok.part holds4_1 0 1511 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_0 1953 1368)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1953 1368 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 736 1217)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 736 1217 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 736)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 736 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.part data3_4 1467 2275)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 1467 2275 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_3 2824 918) (Block.part data3_4 0 1467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2824 918 (by decide +kernel)) (Block.ok.part holds3_4 0 1467 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.part data3_3 660 2164)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 660 2164 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_2 2407 1335) (Block.part data3_3 0 660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2407 1335 (by decide +kernel)) (Block.ok.part holds3_3 0 660 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_2 700 1707)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 700 1707 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_1 2951 791) (Block.part data3_2 0 700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2951 791 (by decide +kernel)) (Block.ok.part holds3_2 0 700 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_1 1533 1418)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 1533 1418 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.part data3_1 178 1355)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 178 1355 (by decide +kernel))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_0 2657 1085) (Block.part data3_1 0 178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2657 1085 (by decide +kernel)) (Block.ok.part holds3_1 0 178 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 1280 1377)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1280 1377 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1280)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1280 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.part data2_10 181 3486)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_10 181 3486 (by decide +kernel))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 420 3246) (Block.part data2_10 0 181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 420 3246 (by decide +kernel)) (Block.ok.part holds2_10 0 181 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 573 3093) (Block.part data2_9 0 420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 573 3093 (by decide +kernel)) (Block.ok.part holds2_9 0 420 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 776 2891) (Block.part data2_8 0 573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 776 2891 (by decide +kernel)) (Block.ok.part holds2_8 0 573 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 1049 2617) (Block.part data2_7 0 776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1049 2617 (by decide +kernel)) (Block.ok.part holds2_7 0 776 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 1434 2232) (Block.part data2_6 0 1049))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1434 2232 (by decide +kernel)) (Block.ok.part holds2_6 0 1049 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 1667 1999) (Block.part data2_5 0 1434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1667 1999 (by decide +kernel)) (Block.ok.part holds2_5 0 1434 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 1978 1689) (Block.part data2_4 0 1667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1978 1689 (by decide +kernel)) (Block.ok.part holds2_4 0 1667 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 2356 1310) (Block.part data2_3 0 1978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2356 1310 (by decide +kernel)) (Block.ok.part holds2_3 0 1978 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2725 941) (Block.part data2_2 0 2356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2725 941 (by decide +kernel)) (Block.ok.part holds2_2 0 2356 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3003 663) (Block.part data2_1 0 2725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3003 663 (by decide +kernel)) (Block.ok.part holds2_1 0 2725 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3003)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3003 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_10 3648 159) data1_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 3648 159 (by decide +kernel)) holds1_11)

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 3503 304) (Block.part data1_10 0 3648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 3503 304 (by decide +kernel)) (Block.ok.part holds1_10 0 3648 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 3389 417) (Block.part data1_9 0 3503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 3389 417 (by decide +kernel)) (Block.ok.part holds1_9 0 3503 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 3310 497) (Block.part data1_8 0 3389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 3310 497 (by decide +kernel)) (Block.ok.part holds1_8 0 3389 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 3270 537) (Block.part data1_7 0 3310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 3270 537 (by decide +kernel)) (Block.ok.part holds1_7 0 3310 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 3495 312) (Block.part data1_6 0 3270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3495 312 (by decide +kernel)) (Block.ok.part holds1_6 0 3270 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 3445 361) (Block.part data1_5 0 3495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3445 361 (by decide +kernel)) (Block.ok.part holds1_5 0 3495 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 3444 363) (Block.part data1_4 0 3445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3444 363 (by decide +kernel)) (Block.ok.part holds1_4 0 3445 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 3525 282) (Block.part data1_3 0 3444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3525 282 (by decide +kernel)) (Block.ok.part holds1_3 0 3444 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3600 207) (Block.part data1_2 0 3525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3600 207 (by decide +kernel)) (Block.ok.part holds1_2 0 3525 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3725 81) (Block.part data1_1 0 3600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3725 81 (by decide +kernel)) (Block.ok.part holds1_1 0 3600 (by decide +kernel)))
