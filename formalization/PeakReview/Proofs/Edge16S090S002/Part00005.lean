module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S090S002.Data

/-! Terminal root 16. The kernel checks every transition on 128,510 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 680 512)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 680 512 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 680)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 680 (by decide +kernel))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_1 2692 1029)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 2692 1029 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.part data3_1 1625 1067)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 1625 1067 (by decide +kernel))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_1 590 1035)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 590 1035 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_0 3409 312) (Block.part data3_1 0 590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3409 312 (by decide +kernel)) (Block.ok.part holds3_1 0 590 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_0 2338 1071)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 2338 1071 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 1088 1250)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1088 1250 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1088)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1088 (by decide +kernel))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.part data2_6 1462 2259)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_6 1462 2259 (by decide +kernel))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_5 2739 981) (Block.part data2_6 0 1462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2739 981 (by decide +kernel)) (Block.ok.part holds2_6 0 1462 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.part data2_5 181 2558)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_5 181 2558 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_4 1257 2463) (Block.part data2_5 0 181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1257 2463 (by decide +kernel)) (Block.ok.part holds2_5 0 181 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_3 2520 1201) (Block.part data2_4 0 1257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2520 1201 (by decide +kernel)) (Block.ok.part holds2_4 0 1257 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_3 176 2344)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 176 2344 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_2 1680 2040) (Block.part data2_3 0 176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1680 2040 (by decide +kernel)) (Block.ok.part holds2_3 0 176 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_1 3265 455) (Block.part data2_2 0 1680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3265 455 (by decide +kernel)) (Block.ok.part holds2_2 0 1680 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.part data2_1 946 2319)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 946 2319 (by decide +kernel))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 2344 1376) (Block.part data2_1 0 946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2344 1376 (by decide +kernel)) (Block.ok.part holds2_1 0 946 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 2344)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 2344 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_10 189 3648)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_10 189 3648 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_9 522 3315) (Block.part data1_10 0 189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 522 3315 (by decide +kernel)) (Block.ok.part holds1_10 0 189 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_8 748 3088) (Block.part data1_9 0 522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 748 3088 (by decide +kernel)) (Block.ok.part holds1_9 0 522 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_7 977 2860) (Block.part data1_8 0 748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 977 2860 (by decide +kernel)) (Block.ok.part holds1_8 0 748 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_6 1379 2457) (Block.part data1_7 0 977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1379 2457 (by decide +kernel)) (Block.ok.part holds1_7 0 977 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_5 1916 1921) (Block.part data1_6 0 1379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1916 1921 (by decide +kernel)) (Block.ok.part holds1_6 0 1379 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_4 2765 1071) (Block.part data1_5 0 1916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2765 1071 (by decide +kernel)) (Block.ok.part holds1_5 0 1916 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_3 3586 251) (Block.part data1_4 0 2765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3586 251 (by decide +kernel)) (Block.ok.part holds1_4 0 2765 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.part data1_3 577 3009)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 577 3009 (by decide +kernel))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 1412 2424) (Block.part data1_3 0 577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1412 2424 (by decide +kernel)) (Block.ok.part holds1_3 0 577 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 2297 1540) (Block.part data1_2 0 1412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2297 1540 (by decide +kernel)) (Block.ok.part holds1_2 0 1412 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3034 802) (Block.part data1_1 0 2297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3034 802 (by decide +kernel)) (Block.ok.part holds1_1 0 2297 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3034)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3034 (by decide +kernel))
