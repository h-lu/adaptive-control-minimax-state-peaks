module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S093S000.Data

/-! Terminal root 16. The kernel checks every transition on 92,791 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S093S000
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

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_0 1849 1442)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1849 1442 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 695 1154)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 695 1154 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 695)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 695 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.part data2_2 1978 1727)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 1978 1727 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_2 400 1578)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 400 1578 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_1 2508 1197) (Block.part data2_2 0 400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2508 1197 (by decide +kernel)) (Block.ok.part holds2_2 0 400 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_1 1184 1324)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 1184 1324 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_0 3471 234) (Block.part data2_1 0 1184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3471 234 (by decide +kernel)) (Block.ok.part holds2_1 0 1184 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.part data2_0 2345 1126)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 2345 1126 (by decide +kernel))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 794 1551)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 794 1551 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 794)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 794 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_7 1201 2353)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_7 1201 2353 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_6 2319 1235) (Block.part data1_7 0 1201))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2319 1235 (by decide +kernel)) (Block.ok.part holds1_7 0 1201 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_5 3419 134) (Block.part data1_6 0 2319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3419 134 (by decide +kernel)) (Block.ok.part holds1_6 0 2319 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.part data1_5 1069 2350)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 1069 2350 (by decide +kernel))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_4 2303 1251) (Block.part data1_5 0 1069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2303 1251 (by decide +kernel)) (Block.ok.part holds1_5 0 1069 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.part data1_4 105 2198)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_4 105 2198 (by decide +kernel))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_3 1744 1810) (Block.part data1_4 0 105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 1744 1810 (by decide +kernel)) (Block.ok.part holds1_4 0 105 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_2 3035 518) (Block.part data1_3 0 1744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3035 518 (by decide +kernel)) (Block.ok.part holds1_3 0 1744 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.part data1_2 1125 1910)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 1125 1910 (by decide +kernel))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_1 2660 894) (Block.part data1_2 0 1125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2660 894 (by decide +kernel)) (Block.ok.part holds1_2 0 1125 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.part data1_1 102 2558)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 102 2558 (by decide +kernel))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 1299 2254) (Block.part data1_1 0 102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 1299 2254 (by decide +kernel)) (Block.ok.part holds1_1 0 102 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 1299)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 1299 (by decide +kernel))
