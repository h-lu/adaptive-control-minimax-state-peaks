module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S054S002.Data

/-! Terminal root 16. The kernel checks every transition on 78,715 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S054S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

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

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 561 1297)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 561 1297 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 561)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 561 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_1 2492 952)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 2492 952 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_1 1084 1408)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 1084 1408 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_1 24 1060)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 24 1060 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_0 2608 835) (Block.part data2_1 0 24))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2608 835 (by decide +kernel)) (Block.ok.part holds2_1 0 24 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 1429 1179)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1429 1179 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1429)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1429 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.part data1_5 2020 1702)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 2020 1702 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_5 45 1975)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 45 1975 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_4 1912 1810) (Block.part data1_5 0 45))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1912 1810 (by decide +kernel)) (Block.ok.part holds1_5 0 45 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.part data1_4 37 1875)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_4 37 1875 (by decide +kernel))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_3 1992 1730) (Block.part data1_4 0 37))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 1992 1730 (by decide +kernel)) (Block.ok.part holds1_4 0 37 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.part data1_3 319 1673)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 319 1673 (by decide +kernel))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_2 2422 1300) (Block.part data1_3 0 319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 2422 1300 (by decide +kernel)) (Block.ok.part holds1_3 0 319 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.part data1_2 839 1583)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 839 1583 (by decide +kernel))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_1 2720 1002) (Block.part data1_2 0 839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2720 1002 (by decide +kernel)) (Block.ok.part holds1_2 0 839 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.part data1_1 768 1952)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 768 1952 (by decide +kernel))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2271 1450) (Block.part data1_1 0 768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2271 1450 (by decide +kernel)) (Block.ok.part holds1_1 0 768 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2271)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2271 (by decide +kernel))
