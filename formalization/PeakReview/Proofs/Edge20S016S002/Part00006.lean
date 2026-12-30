module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S016S002.Data

/-! Terminal root 20. The kernel checks every transition on 159,064 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.part data10_0 699 763)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 699 763 (by decide +kernel))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 699)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 699 (by decide +kernel))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.part data9_1 1660 740)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 1660 740 (by decide +kernel))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.part data9_1 514 1146)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 514 1146 (by decide +kernel))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_0 1894 506) (Block.part data9_1 0 514))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 1894 506 (by decide +kernel)) (Block.ok.part holds9_1 0 514 (by decide +kernel)))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.part data9_0 863 1031)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 863 1031 (by decide +kernel))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 863)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 863 (by decide +kernel))

theorem holds7_6 : Block.ok 20 data7_6 :=
  Block.pass (b := (Block.part data8_4 1505 1724)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_4 1505 1724 (by decide +kernel))

theorem holds7_5 : Block.ok 20 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_3 2291 938) (Block.part data8_4 0 1505))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2291 938 (by decide +kernel)) (Block.ok.part holds8_4 0 1505 (by decide +kernel)))

theorem holds7_4 : Block.ok 20 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_2 2839 390) (Block.part data8_3 0 2291))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2839 390 (by decide +kernel)) (Block.ok.part holds8_3 0 2291 (by decide +kernel)))

theorem holds7_3 : Block.ok 20 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_1 3212 17) (Block.part data8_2 0 2839))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3212 17 (by decide +kernel)) (Block.ok.part holds8_2 0 2839 (by decide +kernel)))

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.part data8_1 559 2653)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 559 2653 (by decide +kernel))

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 1917 1311) (Block.part data8_1 0 559))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 1917 1311 (by decide +kernel)) (Block.ok.part holds8_1 0 559 (by decide +kernel)))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1917)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1917 (by decide +kernel))

theorem holds6_7 : Block.ok 20 data6_7 :=
  Block.pass (b := (Block.part data7_6 951 2630)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_6 951 2630 (by decide +kernel))

theorem holds6_6 : Block.ok 20 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_5 1296 2285) (Block.part data7_6 0 951))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 1296 2285 (by decide +kernel)) (Block.ok.part holds7_6 0 951 (by decide +kernel)))

theorem holds6_5 : Block.ok 20 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_4 1395 2186) (Block.part data7_5 0 1296))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1395 2186 (by decide +kernel)) (Block.ok.part holds7_5 0 1296 (by decide +kernel)))

theorem holds6_4 : Block.ok 20 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 1207 2374) (Block.part data7_4 0 1395))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1207 2374 (by decide +kernel)) (Block.ok.part holds7_4 0 1395 (by decide +kernel)))

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 1062 2519) (Block.part data7_3 0 1207))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1062 2519 (by decide +kernel)) (Block.ok.part holds7_3 0 1207 (by decide +kernel)))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 1380 2201) (Block.part data7_2 0 1062))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1380 2201 (by decide +kernel)) (Block.ok.part holds7_2 0 1062 (by decide +kernel)))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 2319 1262) (Block.part data7_1 0 1380))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2319 1262 (by decide +kernel)) (Block.ok.part holds7_1 0 1380 (by decide +kernel)))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 2319)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 2319 (by decide +kernel))

theorem holds5_9 : Block.ok 20 data5_9 :=
  Block.pass (b := (Block.part data6_7 1478 2472)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_7 1478 2472 (by decide +kernel))

theorem holds5_8 : Block.ok 20 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_6 2779 1171) (Block.part data6_7 0 1478))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2779 1171 (by decide +kernel)) (Block.ok.part holds6_7 0 1478 (by decide +kernel)))

theorem holds5_7 : Block.ok 20 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_5 3858 91) (Block.part data6_6 0 2779))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 3858 91 (by decide +kernel)) (Block.ok.part holds6_6 0 2779 (by decide +kernel)))

theorem holds5_6 : Block.ok 20 data5_6 :=
  Block.pass (b := (Block.part data6_5 793 3065)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 793 3065 (by decide +kernel))

theorem holds5_5 : Block.ok 20 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_4 1375 2575) (Block.part data6_5 0 793))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 1375 2575 (by decide +kernel)) (Block.ok.part holds6_5 0 793 (by decide +kernel)))

theorem holds5_4 : Block.ok 20 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_3 1575 2375) (Block.part data6_4 0 1375))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 1575 2375 (by decide +kernel)) (Block.ok.part holds6_4 0 1375 (by decide +kernel)))

theorem holds5_3 : Block.ok 20 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_2 1894 2055) (Block.part data6_3 0 1575))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1894 2055 (by decide +kernel)) (Block.ok.part holds6_3 0 1575 (by decide +kernel)))

theorem holds5_2 : Block.ok 20 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 2487 1463) (Block.part data6_2 0 1894))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2487 1463 (by decide +kernel)) (Block.ok.part holds6_2 0 1894 (by decide +kernel)))

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 3108 841) (Block.part data6_1 0 2487))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 3108 841 (by decide +kernel)) (Block.ok.part holds6_1 0 2487 (by decide +kernel)))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 3108)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 3108 (by decide +kernel))

theorem holds4_10 : Block.ok 20 data4_10 :=
  Block.pass (b := (Block.part data5_9 726 3034)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_9 726 3034 (by decide +kernel))

theorem holds4_9 : Block.ok 20 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_8 1326 2434) (Block.part data5_9 0 726))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 1326 2434 (by decide +kernel)) (Block.ok.part holds5_9 0 726 (by decide +kernel)))

theorem holds4_8 : Block.ok 20 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_7 1995 1765) (Block.part data5_8 0 1326))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 1995 1765 (by decide +kernel)) (Block.ok.part holds5_8 0 1326 (by decide +kernel)))

theorem holds4_7 : Block.ok 20 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_6 2675 1085) (Block.part data5_7 0 1995))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 2675 1085 (by decide +kernel)) (Block.ok.part holds5_7 0 1995 (by decide +kernel)))

theorem holds4_6 : Block.ok 20 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_5 3292 468) (Block.part data5_6 0 2675))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3292 468 (by decide +kernel)) (Block.ok.part holds5_6 0 2675 (by decide +kernel)))

theorem holds4_5 : Block.ok 20 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_4 3655 105) (Block.part data5_5 0 3292))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3655 105 (by decide +kernel)) (Block.ok.part holds5_5 0 3292 (by decide +kernel)))

theorem holds4_4 : Block.ok 20 data4_4 :=
  Block.pass (b := (Block.part data5_4 68 3587)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 68 3587 (by decide +kernel))

theorem holds4_3 : Block.ok 20 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 234 3526) (Block.part data5_4 0 68))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 234 3526 (by decide +kernel)) (Block.ok.part holds5_4 0 68 (by decide +kernel)))

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 3691 69) (Block.add data5_2 (Block.part data5_3 0 234)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3691 69 (by decide +kernel)) (Block.ok.add holds5_2 (Block.ok.part holds5_3 0 234 (by decide +kernel))))

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 3647 113) (Block.part data5_1 0 3691))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3647 113 (by decide +kernel)) (Block.ok.part holds5_1 0 3691 (by decide +kernel)))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 3647)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 3647 (by decide +kernel))
