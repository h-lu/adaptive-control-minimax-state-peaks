module

public import PeakReview.Proofs.Press8.Part00287

/-! Terminal root 8. The kernel checks every transition on 7,943 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_0 : Block.ok 8 data13_0 :=
  Block.pass (b := (Block.add data14_0 data14_1)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 holds14_1)

theorem holds12_0 : Block.ok 8 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 8 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 8 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 8 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 8 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 8 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 8 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 8 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 8 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 8 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 8 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 8 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 8 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 8 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 8 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 8 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 8 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 8 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_0 : Block.ok 8 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 8 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_0 : Block.ok 8 data2_0 :=
  Block.pass (b := data3_0) (pressureRule 8 domain) domain
    (by decide +kernel)
    holds3_0

theorem holds1_0 : Block.ok 8 data1_0 :=
  Block.pass (b := data2_0) (pressureRule 8 domain) domain
    (by decide +kernel)
    holds2_0

theorem holds0_0 : Block.ok 8 data0_0 :=
  Block.pass (b := data1_0) (pressureRule 8 domain) domain
    (by decide +kernel)
    holds1_0

theorem from_clear (h : Mesh.Depth.clear 8 250) :
    verifyTree (termNode 8) 144 (termRoot 8) = true :=
  Block.from_root (v := data0_0) (pressureRule 8 domain) domain
    (by decide +kernel) holds0_0 h
