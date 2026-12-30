module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S013S000.Data

/-! Terminal root 20. The kernel checks every transition on 73,448 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S013S000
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
  Block.pass (b := (Block.part data4_0 271 1061)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 271 1061 (by decide +kernel))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 271)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 271 (by decide +kernel))

theorem holds2_3 : Block.ok 20 data2_3 :=
  Block.pass (b := (Block.part data3_1 797 1780)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 797 1780 (by decide +kernel))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_0 2207 370) (Block.part data3_1 0 797))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2207 370 (by decide +kernel)) (Block.ok.part holds3_1 0 797 (by decide +kernel)))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.part data3_0 1313 894)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1313 894 (by decide +kernel))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1313)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1313 (by decide +kernel))

theorem holds1_5 : Block.ok 20 data1_5 :=
  Block.pass (b := (Block.part data2_3 238 2839)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 238 2839 (by decide +kernel))

theorem holds1_4 : Block.ok 20 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_2 948 2128) (Block.part data2_3 0 238))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 948 2128 (by decide +kernel)) (Block.ok.part holds2_3 0 238 (by decide +kernel)))

theorem holds1_3 : Block.ok 20 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_1 2032 1044) (Block.part data2_2 0 948))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2032 1044 (by decide +kernel)) (Block.ok.part holds2_2 0 948 (by decide +kernel)))

theorem holds1_2 : Block.ok 20 data1_2 :=
  Block.pass (b := (Block.part data2_1 500 1532)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 500 1532 (by decide +kernel))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 1924 1152) (Block.part data2_1 0 500))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 1924 1152 (by decide +kernel)) (Block.ok.part holds2_1 0 500 (by decide +kernel)))

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1924)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1924 (by decide +kernel))

theorem holds0_7 : Block.ok 20 data0_7 :=
  Block.pass (b := (Block.part data1_5 52 3719)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 52 3719 (by decide +kernel))

theorem holds0_6 : Block.ok 20 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_4 420 3350) (Block.part data1_5 0 52))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 420 3350 (by decide +kernel)) (Block.ok.part holds1_5 0 52 (by decide +kernel)))

theorem holds0_5 : Block.ok 20 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_3 1425 2346) (Block.part data1_4 0 420))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 1425 2346 (by decide +kernel)) (Block.ok.part holds1_4 0 420 (by decide +kernel)))

theorem holds0_4 : Block.ok 20 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_2 2366 1404) (Block.part data1_3 0 1425))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 2366 1404 (by decide +kernel)) (Block.ok.part holds1_3 0 1425 (by decide +kernel)))

theorem holds0_3 : Block.ok 20 data0_3 :=
  Block.pass (b := (Block.part data1_2 75 2291)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 75 2291 (by decide +kernel))

theorem holds0_2 : Block.ok 20 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 1696 2075) (Block.part data1_2 0 75))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 1696 2075 (by decide +kernel)) (Block.ok.part holds1_2 0 75 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2674 1096) (Block.part data1_1 0 1696))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2674 1096 (by decide +kernel)) (Block.ok.part holds1_1 0 1696 (by decide +kernel)))

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2674)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2674 (by decide +kernel))
