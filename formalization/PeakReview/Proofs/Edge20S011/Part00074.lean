module

public import PeakReview.Proofs.Edge20S011.Part00069

/-! Terminal root 20. The kernel checks every transition on 95,395 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 1483 2267) (Block.part data8_2 0 3008))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1483 2267 (by decide +kernel)) (Block.ok.part holds8_2 0 3008 (by decide +kernel)))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 1483))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 1483 (by decide +kernel)))

theorem holds6_6 : Block.ok 20 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_8 2166 1639) data7_9)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2166 1639 (by decide +kernel)) holds7_9)

theorem holds6_5 : Block.ok 20 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_7 531 3274) (Block.part data7_8 0 2166))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 531 3274 (by decide +kernel)) (Block.ok.part holds7_8 0 2166 (by decide +kernel)))

theorem holds6_4 : Block.ok 20 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_5 2715 1090) (Block.add data7_6 (Block.part data7_7 0 531)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2715 1090 (by decide +kernel)) (Block.ok.add holds7_6 (Block.ok.part holds7_7 0 531 (by decide +kernel))))

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_4 1129 2676) (Block.part data7_5 0 2715))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1129 2676 (by decide +kernel)) (Block.ok.part holds7_5 0 2715 (by decide +kernel)))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 3236 569) (Block.add data7_3 (Block.part data7_4 0 1129)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3236 569 (by decide +kernel)) (Block.ok.add holds7_3 (Block.ok.part holds7_4 0 1129 (by decide +kernel))))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 1523 2282) (Block.part data7_2 0 3236))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1523 2282 (by decide +kernel)) (Block.ok.part holds7_2 0 3236 (by decide +kernel)))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 1523))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 1523 (by decide +kernel)))

theorem holds5_4 : Block.ok 20 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_5 2123 1531) data6_6)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2123 1531 (by decide +kernel)) holds6_6)

theorem holds5_3 : Block.ok 20 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_4 659 2995) (Block.part data6_5 0 2123))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 659 2995 (by decide +kernel)) (Block.ok.part holds6_5 0 2123 (by decide +kernel)))

theorem holds5_2 : Block.ok 20 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 2920 734) (Block.add data6_3 (Block.part data6_4 0 659)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2920 734 (by decide +kernel)) (Block.ok.add holds6_3 (Block.ok.part holds6_4 0 659 (by decide +kernel))))

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 1485 2169) (Block.part data6_2 0 2920))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1485 2169 (by decide +kernel)) (Block.ok.part holds6_2 0 2920 (by decide +kernel)))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 1485))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 1485 (by decide +kernel)))

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_3 1295 2083) data5_4)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1295 2083 (by decide +kernel)) holds5_4)

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 2367 1011) (Block.add data5_2 (Block.part data5_3 0 1295)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2367 1011 (by decide +kernel)) (Block.ok.add holds5_2 (Block.ok.part holds5_3 0 1295 (by decide +kernel))))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 2367))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 2367 (by decide +kernel)))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.part data4_2 236 3784)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 236 3784 (by decide +kernel))

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 245 3775) (Block.part data4_2 0 236))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 245 3775 (by decide +kernel)) (Block.ok.part holds4_2 0 236 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 245))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 245 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.part data3_2 201 3542)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 201 3542 (by decide +kernel))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 345 3397) (Block.part data3_2 0 201))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 345 3397 (by decide +kernel)) (Block.ok.part holds3_2 0 201 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 345))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 345 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 1580 1683) data2_2)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 1580 1683 (by decide +kernel)) holds2_2)

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 1580))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 1580 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.part data1_1 15 3613)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 15 3613 (by decide +kernel))

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 15))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 15 (by decide +kernel)))
