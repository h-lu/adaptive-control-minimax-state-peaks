module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S026S000.Data

/-! Terminal root 16. The kernel checks every transition on 124,792 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_0 1642 462)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1642 462 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 762 880)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 762 880 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 762)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 762 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.part data3_2 2159 926)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 2159 926 (by decide +kernel))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_2 1426 733)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 1426 733 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.part data3_2 559 867)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 559 867 (by decide +kernel))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_1 2130 955) (Block.part data3_2 0 559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2130 955 (by decide +kernel)) (Block.ok.part holds3_2 0 559 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.part data3_1 432 1698)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 432 1698 (by decide +kernel))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_0 1988 1097) (Block.part data3_1 0 432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 1988 1097 (by decide +kernel)) (Block.ok.part holds3_1 0 432 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 963 1025)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 963 1025 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 963)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 963 (by decide +kernel))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.part data2_7 694 2965)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_7 694 2965 (by decide +kernel))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_6 1427 2232) (Block.part data2_7 0 694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1427 2232 (by decide +kernel)) (Block.ok.part holds2_7 0 694 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_5 2455 1204) (Block.part data2_6 0 1427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2455 1204 (by decide +kernel)) (Block.ok.part holds2_6 0 1427 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_4 3276 383) (Block.part data2_5 0 2455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 3276 383 (by decide +kernel)) (Block.ok.part holds2_5 0 2455 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_4 229 3047)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_4 229 3047 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 649 3010) (Block.part data2_4 0 229))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 649 3010 (by decide +kernel)) (Block.ok.part holds2_4 0 229 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 754 2905) (Block.part data2_3 0 649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 754 2905 (by decide +kernel)) (Block.ok.part holds2_3 0 649 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 1364 2295) (Block.part data2_2 0 754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 1364 2295 (by decide +kernel)) (Block.ok.part holds2_2 0 754 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 2400 1259) (Block.part data2_1 0 1364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2400 1259 (by decide +kernel)) (Block.ok.part holds2_1 0 1364 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 2400)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 2400 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.part data1_9 215 3710)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_9 215 3710 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_8 492 3433) (Block.part data1_9 0 215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 492 3433 (by decide +kernel)) (Block.ok.part holds1_9 0 215 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_7 976 2949) (Block.part data1_8 0 492))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 976 2949 (by decide +kernel)) (Block.ok.part holds1_8 0 492 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_6 1728 2197) (Block.part data1_7 0 976))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1728 2197 (by decide +kernel)) (Block.ok.part holds1_7 0 976 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_5 2457 1468) (Block.part data1_6 0 1728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 2457 1468 (by decide +kernel)) (Block.ok.part holds1_6 0 1728 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_4 3196 729) (Block.part data1_5 0 2457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3196 729 (by decide +kernel)) (Block.ok.part holds1_5 0 2457 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.part data1_4 59 3137)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_4 59 3137 (by decide +kernel))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 607 3318) (Block.part data1_4 0 59))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 607 3318 (by decide +kernel)) (Block.ok.part holds1_4 0 59 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 1185 2740) (Block.part data1_3 0 607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1185 2740 (by decide +kernel)) (Block.ok.part holds1_3 0 607 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 1949 1976) (Block.part data1_2 0 1185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 1949 1976 (by decide +kernel)) (Block.ok.part holds1_2 0 1185 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2887 1038) (Block.part data1_1 0 1949))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2887 1038 (by decide +kernel)) (Block.ok.part holds1_1 0 1949 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2887)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2887 (by decide +kernel))
