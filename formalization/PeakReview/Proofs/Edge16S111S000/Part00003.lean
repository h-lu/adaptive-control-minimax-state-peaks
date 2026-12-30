module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S111S000.Data

/-! Terminal root 16. The kernel checks every transition on 90,696 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S111S000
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

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_0 914 945)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 914 945 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 304 610)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 304 610 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 304)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 304 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.part data2_2 1712 1086)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 1712 1086 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_2 792 920)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 792 920 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_1 2416 382) (Block.part data2_2 0 792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2416 382 (by decide +kernel)) (Block.ok.part holds2_2 0 792 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_1 1224 1192)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 1224 1192 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_1 100 1124)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 100 1124 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_0 1965 832) (Block.part data2_1 0 100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 1965 832 (by decide +kernel)) (Block.ok.part holds2_1 0 100 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 1058 907)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1058 907 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1058)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1058 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_7 1358 2286)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_7 1358 2286 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_6 2898 745) (Block.part data1_7 0 1358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2898 745 (by decide +kernel)) (Block.ok.part holds1_7 0 1358 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_6 847 2051)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_6 847 2051 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_5 2547 1096) (Block.part data1_6 0 847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 2547 1096 (by decide +kernel)) (Block.ok.part holds1_6 0 847 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.part data1_5 544 2003)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 544 2003 (by decide +kernel))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_4 1865 1778) (Block.part data1_5 0 544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1865 1778 (by decide +kernel)) (Block.ok.part holds1_5 0 544 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_3 2980 663) (Block.part data1_4 0 1865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2980 663 (by decide +kernel)) (Block.ok.part holds1_4 0 1865 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.part data1_3 500 2480)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 500 2480 (by decide +kernel))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_2 1958 1685) (Block.part data1_3 0 500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1958 1685 (by decide +kernel)) (Block.ok.part holds1_3 0 500 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_1 3405 238) (Block.part data1_2 0 1958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3405 238 (by decide +kernel)) (Block.ok.part holds1_2 0 1958 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.part data1_1 1178 2227)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 1178 2227 (by decide +kernel))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2465 1178) (Block.part data1_1 0 1178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2465 1178 (by decide +kernel)) (Block.ok.part holds1_1 0 1178 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2465)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2465 (by decide +kernel))
