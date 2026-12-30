module

public import PeakReview.Proofs.Edge16S088.Part00006

/-! Terminal root 16. The kernel checks every transition on 70,181 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S088
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 3414)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 3414 (by decide +kernel))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 1512 1452) data13_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 1512 1452 (by decide +kernel)) holds13_2)

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 1512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 1512 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_1 1532 2318)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 1532 2318 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 2812 1037) (Block.part data12_1 0 1532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 2812 1037 (by decide +kernel)) (Block.ok.part holds12_1 0 1532 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 2812)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 2812 (by decide +kernel))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 2673 98) data11_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2673 98 (by decide +kernel)) holds11_2)

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 2564 207) (Block.part data11_1 0 2673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2564 207 (by decide +kernel)) (Block.ok.part holds11_1 0 2673 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 2564)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 2564 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 2944 194) data10_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2944 194 (by decide +kernel)) holds10_2)

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 2920 218) (Block.part data10_1 0 2944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2920 218 (by decide +kernel)) (Block.ok.part holds10_1 0 2944 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2920)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2920 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 1508 1675) data9_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1508 1675 (by decide +kernel)) holds9_2)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 1508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 1508 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3937 33) data8_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3937 33 (by decide +kernel)) holds8_1)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3937)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3937 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_1 9 2995)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 9 2995 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 9))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 9 (by decide +kernel)))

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
