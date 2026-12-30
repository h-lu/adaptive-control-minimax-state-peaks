module

public import PeakReview.Proofs.Edge16S006.Part00013

/-! Terminal root 16. The kernel checks every transition on 72,268 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 3336 137) (Block.part data11_2 0 3441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3336 137 (by decide +kernel)) (Block.ok.part holds11_2 0 3441 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 3384 89) (Block.part data11_1 0 3336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3384 89 (by decide +kernel)) (Block.ok.part holds11_1 0 3336 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 3384)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 3384 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_3 3524 92) data10_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3524 92 (by decide +kernel)) holds10_4)

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_2 3427 188) (Block.part data10_3 0 3524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3427 188 (by decide +kernel)) (Block.ok.part holds10_3 0 3524 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 3392 224) (Block.part data10_2 0 3427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3392 224 (by decide +kernel)) (Block.ok.part holds10_2 0 3427 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 3514 101) (Block.part data10_1 0 3392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3514 101 (by decide +kernel)) (Block.ok.part holds10_1 0 3392 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 3514)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 3514 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 2500 880) data9_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2500 880 (by decide +kernel)) holds9_4)

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 1626 1754) (Block.part data9_3 0 2500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1626 1754 (by decide +kernel)) (Block.ok.part holds9_3 0 2500 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 731 2649) (Block.part data9_2 0 1626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 731 2649 (by decide +kernel)) (Block.ok.part holds9_2 0 1626 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 731 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 2182 1213) data8_3)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2182 1213 (by decide +kernel)) holds8_3)

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 1049 2346) (Block.part data8_2 0 2182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1049 2346 (by decide +kernel)) (Block.ok.part holds8_2 0 2182 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 1049))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 1049 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 1608 1617) data7_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1608 1617 (by decide +kernel)) holds7_2)

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 1608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 1608 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 3213 9) data6_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 3213 9 (by decide +kernel)) holds6_1)

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 3213)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 3213 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 data5_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 holds5_1)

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
