module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S016S000.Data

/-! Terminal root 20. The kernel checks every transition on 161,350 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds15_0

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

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.part data9_0 1140 2017)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 1140 2017 (by decide +kernel))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1140)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1140 (by decide +kernel))

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_0 3553 53) data8_1)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3553 53 (by decide +kernel)) holds8_1)

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.part data8_0 842 2711)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 842 2711 (by decide +kernel))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 842)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 842 (by decide +kernel))

theorem holds6_4 : Block.ok 20 data6_4 :=
  Block.pass (b := (Block.part data7_2 491 3226)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 491 3226 (by decide +kernel))

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 1117 2599) (Block.part data7_2 0 491))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1117 2599 (by decide +kernel)) (Block.ok.part holds7_2 0 491 (by decide +kernel)))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 2767 949) (Block.part data7_1 0 1117))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2767 949 (by decide +kernel)) (Block.ok.part holds7_1 0 1117 (by decide +kernel)))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.part data7_0 1377 1390)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1377 1390 (by decide +kernel))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1377)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1377 (by decide +kernel))

theorem holds5_6 : Block.ok 20 data5_6 :=
  Block.pass (b := (Block.part data6_4 253 3329)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 253 3329 (by decide +kernel))

theorem holds5_5 : Block.ok 20 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_3 612 2970) (Block.part data6_4 0 253))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 612 2970 (by decide +kernel)) (Block.ok.part holds6_4 0 253 (by decide +kernel)))

theorem holds5_4 : Block.ok 20 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_2 1270 2312) (Block.part data6_3 0 612))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1270 2312 (by decide +kernel)) (Block.ok.part holds6_3 0 612 (by decide +kernel)))

theorem holds5_3 : Block.ok 20 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_1 2468 1114) (Block.part data6_2 0 1270))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2468 1114 (by decide +kernel)) (Block.ok.part holds6_2 0 1270 (by decide +kernel)))

theorem holds5_2 : Block.ok 20 data5_2 :=
  Block.pass (b := (Block.part data6_1 377 2091)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 377 2091 (by decide +kernel))

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 1817 1765) (Block.part data6_1 0 377))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 1817 1765 (by decide +kernel)) (Block.ok.part holds6_1 0 377 (by decide +kernel)))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1817)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1817 (by decide +kernel))

theorem holds4_7 : Block.ok 20 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_5 3357 136) data5_6)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3357 136 (by decide +kernel)) holds5_6)

theorem holds4_6 : Block.ok 20 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_4 3280 213) (Block.part data5_5 0 3357))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3280 213 (by decide +kernel)) (Block.ok.part holds5_5 0 3357 (by decide +kernel)))

theorem holds4_5 : Block.ok 20 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_3 3222 270) (Block.part data5_4 0 3280))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3222 270 (by decide +kernel)) (Block.ok.part holds5_4 0 3280 (by decide +kernel)))

theorem holds4_4 : Block.ok 20 data4_4 :=
  Block.pass (b := (Block.part data5_3 329 2893)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 329 2893 (by decide +kernel))

theorem holds4_3 : Block.ok 20 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 1103 2390) (Block.part data5_3 0 329))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1103 2390 (by decide +kernel)) (Block.ok.part holds5_3 0 329 (by decide +kernel)))

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 1835 1658) (Block.part data5_2 0 1103))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1835 1658 (by decide +kernel)) (Block.ok.part holds5_2 0 1103 (by decide +kernel)))

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2475 1017) (Block.part data5_1 0 1835))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2475 1017 (by decide +kernel)) (Block.ok.part holds5_1 0 1835 (by decide +kernel)))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2475)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2475 (by decide +kernel))

theorem holds3_8 : Block.ok 20 data3_8 :=
  Block.pass (b := (Block.part data4_7 54 3942)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_7 54 3942 (by decide +kernel))

theorem holds3_7 : Block.ok 20 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_6 222 3773) (Block.part data4_7 0 54))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 222 3773 (by decide +kernel)) (Block.ok.part holds4_7 0 54 (by decide +kernel)))

theorem holds3_6 : Block.ok 20 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 230 3765) (Block.part data4_6 0 222))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 230 3765 (by decide +kernel)) (Block.ok.part holds4_6 0 222 (by decide +kernel)))

theorem holds3_5 : Block.ok 20 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 675 3320) (Block.part data4_5 0 230))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 675 3320 (by decide +kernel)) (Block.ok.part holds4_5 0 230 (by decide +kernel)))

theorem holds3_4 : Block.ok 20 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 1411 2584) (Block.part data4_4 0 675))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 1411 2584 (by decide +kernel)) (Block.ok.part holds4_4 0 675 (by decide +kernel)))

theorem holds3_3 : Block.ok 20 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 2016 1979) (Block.part data4_3 0 1411))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2016 1979 (by decide +kernel)) (Block.ok.part holds4_3 0 1411 (by decide +kernel)))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 2647 1348) (Block.part data4_2 0 2016))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2647 1348 (by decide +kernel)) (Block.ok.part holds4_2 0 2016 (by decide +kernel)))

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3274 721) (Block.part data4_1 0 2647))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3274 721 (by decide +kernel)) (Block.ok.part holds4_1 0 2647 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3274)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3274 (by decide +kernel))

theorem holds2_8 : Block.ok 20 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_7 3678 208) data3_8)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 3678 208 (by decide +kernel)) holds3_8)

theorem holds2_7 : Block.ok 20 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 3598 287) (Block.part data3_7 0 3678))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 3598 287 (by decide +kernel)) (Block.ok.part holds3_7 0 3678 (by decide +kernel)))

theorem holds2_6 : Block.ok 20 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 3292 594) (Block.part data3_6 0 3598))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3292 594 (by decide +kernel)) (Block.ok.part holds3_6 0 3598 (by decide +kernel)))

theorem holds2_5 : Block.ok 20 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 3480 406) (Block.part data3_5 0 3292))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3480 406 (by decide +kernel)) (Block.ok.part holds3_5 0 3292 (by decide +kernel)))

theorem holds2_4 : Block.ok 20 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 3574 311) (Block.part data3_4 0 3480))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3574 311 (by decide +kernel)) (Block.ok.part holds3_4 0 3480 (by decide +kernel)))

theorem holds2_3 : Block.ok 20 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 3462 424) (Block.part data3_3 0 3574))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 3462 424 (by decide +kernel)) (Block.ok.part holds3_3 0 3574 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 3392 494) (Block.part data3_2 0 3462))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3392 494 (by decide +kernel)) (Block.ok.part holds3_2 0 3462 (by decide +kernel)))
