module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S013S001.Data

/-! Terminal root 20. The kernel checks every transition on 75,018 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S013S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.part data4_0 1230 907)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1230 907 (by decide +kernel))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1230)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1230 (by decide +kernel))

theorem holds2_3 : Block.ok 20 data2_3 :=
  Block.pass (b := (Block.part data3_1 1957 1197)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 1957 1197 (by decide +kernel))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.part data3_1 672 1285)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 672 1285 (by decide +kernel))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 1952 1201) (Block.part data3_1 0 672))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 1952 1201 (by decide +kernel)) (Block.ok.part holds3_1 0 672 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1952)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1952 (by decide +kernel))

theorem holds1_5 : Block.ok 20 data1_5 :=
  Block.pass (b := (Block.part data2_3 1683 1517)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 1683 1517 (by decide +kernel))

theorem holds1_4 : Block.ok 20 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_2 2876 323) (Block.part data2_3 0 1683))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2876 323 (by decide +kernel)) (Block.ok.part holds2_3 0 1683 (by decide +kernel)))

theorem holds1_3 : Block.ok 20 data1_3 :=
  Block.pass (b := (Block.part data2_2 1070 1806)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 1070 1806 (by decide +kernel))

theorem holds1_2 : Block.ok 20 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2568 632) (Block.part data2_2 0 1070))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2568 632 (by decide +kernel)) (Block.ok.part holds2_2 0 1070 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.part data2_1 11 2557)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 11 2557 (by decide +kernel))

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 11))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 11 (by decide +kernel)))

theorem holds0_7 : Block.ok 20 data0_7 :=
  Block.pass (b := (Block.part data1_5 1774 1820)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 1774 1820 (by decide +kernel))

theorem holds0_6 : Block.ok 20 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_4 3053 541) (Block.part data1_5 0 1774))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3053 541 (by decide +kernel)) (Block.ok.part holds1_5 0 1774 (by decide +kernel)))

theorem holds0_5 : Block.ok 20 data0_5 :=
  Block.pass (b := (Block.part data1_4 254 2799)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_4 254 2799 (by decide +kernel))

theorem holds0_4 : Block.ok 20 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 1241 2353) (Block.part data1_4 0 254))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 1241 2353 (by decide +kernel)) (Block.ok.part holds1_4 0 254 (by decide +kernel)))

theorem holds0_3 : Block.ok 20 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 2371 1223) (Block.part data1_3 0 1241))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 2371 1223 (by decide +kernel)) (Block.ok.part holds1_3 0 1241 (by decide +kernel)))

theorem holds0_2 : Block.ok 20 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3366 228) (Block.part data1_2 0 2371))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3366 228 (by decide +kernel)) (Block.ok.part holds1_2 0 2371 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.part data1_1 228 3138)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 228 3138 (by decide +kernel))

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 228))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 228 (by decide +kernel)))
