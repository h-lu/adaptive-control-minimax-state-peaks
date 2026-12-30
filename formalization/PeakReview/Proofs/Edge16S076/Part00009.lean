module

public import PeakReview.Proofs.Edge16S076.Part00006

/-! Terminal root 16. The kernel checks every transition on 50,477 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S076
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 3039 760) (Block.part data10_2 0 3271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3039 760 (by decide +kernel)) (Block.ok.part holds10_2 0 3271 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 3144 654) (Block.part data10_1 0 3039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3144 654 (by decide +kernel)) (Block.ok.part holds10_1 0 3039 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 3144)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 3144 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 2146 1484) data9_3)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2146 1484 (by decide +kernel)) holds9_3)

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 818 2813) (Block.part data9_2 0 2146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 818 2813 (by decide +kernel)) (Block.ok.part holds9_2 0 2146 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 818 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 1713 2091) data8_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1713 2091 (by decide +kernel)) holds8_2)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 1713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 1713 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3921 85) data7_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3921 85 (by decide +kernel)) holds7_1)

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3921)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3921 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 data6_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 holds6_1)

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := data3_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds3_0

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := data2_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds2_0

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := data1_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds1_0
