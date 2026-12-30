module

public import PeakReview.Proofs.Edge20S006.Part00062

/-! Terminal root 20. The kernel checks every transition on 117,046 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_6 : Block.ok 20 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_7 3632 379) (Block.add data8_8 (Block.part data8_9 0 778)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 3632 379 (by decide +kernel)) (Block.ok.add holds8_8 (Block.ok.part holds8_9 0 778 (by decide +kernel))))

theorem holds7_5 : Block.ok 20 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_6 2487 1523) (Block.part data8_7 0 3632))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2487 1523 (by decide +kernel)) (Block.ok.part holds8_7 0 3632 (by decide +kernel)))

theorem holds7_4 : Block.ok 20 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_5 1319 2692) (Block.part data8_6 0 2487))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 1319 2692 (by decide +kernel)) (Block.ok.part holds8_6 0 2487 (by decide +kernel)))

theorem holds7_3 : Block.ok 20 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_3 4004 7) (Block.add data8_4 (Block.part data8_5 0 1319)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 4004 7 (by decide +kernel)) (Block.ok.add holds8_4 (Block.ok.part holds8_5 0 1319 (by decide +kernel))))

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 2706 1304) (Block.part data8_3 0 4004))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2706 1304 (by decide +kernel)) (Block.ok.part holds8_3 0 4004 (by decide +kernel)))

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 1374 2637) (Block.part data8_2 0 2706))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1374 2637 (by decide +kernel)) (Block.ok.part holds8_2 0 2706 (by decide +kernel)))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 1374))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 1374 (by decide +kernel)))

theorem holds6_6 : Block.ok 20 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_8 2202 1658) data7_9)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2202 1658 (by decide +kernel)) holds7_9)

theorem holds6_5 : Block.ok 20 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_7 642 3218) (Block.part data7_8 0 2202))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 642 3218 (by decide +kernel)) (Block.ok.part holds7_8 0 2202 (by decide +kernel)))

theorem holds6_4 : Block.ok 20 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_5 2888 971) (Block.add data7_6 (Block.part data7_7 0 642)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2888 971 (by decide +kernel)) (Block.ok.add holds7_6 (Block.ok.part holds7_7 0 642 (by decide +kernel))))

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_4 1343 2517) (Block.part data7_5 0 2888))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1343 2517 (by decide +kernel)) (Block.ok.part holds7_5 0 2888 (by decide +kernel)))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 3546 314) (Block.add data7_3 (Block.part data7_4 0 1343)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3546 314 (by decide +kernel)) (Block.ok.add holds7_3 (Block.ok.part holds7_4 0 1343 (by decide +kernel))))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 1777 2083) (Block.part data7_2 0 3546))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1777 2083 (by decide +kernel)) (Block.ok.part holds7_2 0 3546 (by decide +kernel)))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 1777))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 1777 (by decide +kernel)))

theorem holds5_4 : Block.ok 20 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_5 2275 1455) data6_6)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2275 1455 (by decide +kernel)) holds6_6)

theorem holds5_3 : Block.ok 20 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_4 902 2827) (Block.part data6_5 0 2275))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 902 2827 (by decide +kernel)) (Block.ok.part holds6_5 0 2275 (by decide +kernel)))

theorem holds5_2 : Block.ok 20 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 3137 592) (Block.add data6_3 (Block.part data6_4 0 902)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 3137 592 (by decide +kernel)) (Block.ok.add holds6_3 (Block.ok.part holds6_4 0 902 (by decide +kernel))))

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 1541 2189) (Block.part data6_2 0 3137))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1541 2189 (by decide +kernel)) (Block.ok.part holds6_2 0 3137 (by decide +kernel)))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 1541))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 1541 (by decide +kernel)))

theorem holds4_3 : Block.ok 20 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 2735 750) data5_4)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2735 750 (by decide +kernel)) holds5_4)

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 2044 1441) (Block.part data5_3 0 2735))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2044 1441 (by decide +kernel)) (Block.ok.part holds5_3 0 2735 (by decide +kernel)))

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 1065 2420) (Block.part data5_2 0 2044))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1065 2420 (by decide +kernel)) (Block.ok.part holds5_2 0 2044 (by decide +kernel)))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 1065))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 1065 (by decide +kernel)))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 2463 743) data4_3)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2463 743 (by decide +kernel)) holds4_3)

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 1449 1758) (Block.part data4_2 0 2463))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1449 1758 (by decide +kernel)) (Block.ok.part holds4_2 0 2463 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 1449))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 1449 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.part data3_2 219 3624)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 219 3624 (by decide +kernel))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 272 3571) (Block.part data3_2 0 219))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 272 3571 (by decide +kernel)) (Block.ok.part holds3_2 0 219 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 272))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 272 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 1848 1399) data2_2)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 1848 1399 (by decide +kernel)) holds2_2)

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 1848))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 1848 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.part data1_1 81 3628)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 81 3628 (by decide +kernel))

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 81))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 81 (by decide +kernel)))
