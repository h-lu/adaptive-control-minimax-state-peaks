module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S093S001.Data

/-! Terminal root 16. The kernel checks every transition on 100,039 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S093S001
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

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 793 862)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 793 862 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 793)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 793 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.part data3_1 1269 1330)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 1269 1330 (by decide +kernel))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_0 2588 10) (Block.part data3_1 0 1269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2588 10 (by decide +kernel)) (Block.ok.part holds3_1 0 1269 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 1214 1374)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1214 1374 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1214)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1214 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.part data2_3 2084 1499)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 2084 1499 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_3 303 1781)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 303 1781 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_2 2007 1576) (Block.part data2_3 0 303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2007 1576 (by decide +kernel)) (Block.ok.part holds2_3 0 303 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_2 329 1678)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 329 1678 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_1 1893 1690) (Block.part data2_2 0 329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 1893 1690 (by decide +kernel)) (Block.ok.part holds2_2 0 329 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_0 3516 66) (Block.part data2_1 0 1893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3516 66 (by decide +kernel)) (Block.ok.part holds2_1 0 1893 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 1735 1781)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1735 1781 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1735)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1735 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_7 1854 1844)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_7 1854 1844 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_6 3543 154) (Block.part data1_7 0 1854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 3543 154 (by decide +kernel)) (Block.ok.part holds1_7 0 1854 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_6 1391 2152)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_6 1391 2152 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_5 2778 920) (Block.part data1_6 0 1391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 2778 920 (by decide +kernel)) (Block.ok.part holds1_6 0 1391 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.part data1_5 440 2338)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 440 2338 (by decide +kernel))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_4 2033 1664) (Block.part data1_5 0 440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2033 1664 (by decide +kernel)) (Block.ok.part holds1_5 0 440 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_3 3568 130) (Block.part data1_4 0 2033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3568 130 (by decide +kernel)) (Block.ok.part holds1_4 0 2033 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.part data1_3 1185 2383)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 1185 2383 (by decide +kernel))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_2 2289 1408) (Block.part data1_3 0 1185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 2289 1408 (by decide +kernel)) (Block.ok.part holds1_3 0 1185 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_1 3511 187) (Block.part data1_2 0 2289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3511 187 (by decide +kernel)) (Block.ok.part holds1_2 0 2289 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.part data1_1 1083 2428)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 1083 2428 (by decide +kernel))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2357 1340) (Block.part data1_1 0 1083))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2357 1340 (by decide +kernel)) (Block.ok.part holds1_1 0 1083 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2357)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2357 (by decide +kernel))
