module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S014S004.Data

/-! Terminal root 20. The kernel checks every transition on 154,773 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := data17_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds17_0

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := data16_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.part data13_0 1477 1936)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 1477 1936 (by decide +kernel))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 1477)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 1477 (by decide +kernel))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 2022 162) data12_1)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 2022 162 (by decide +kernel)) holds12_1)

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 2022)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 2022 (by decide +kernel))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.part data11_1 1026 2288)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 1026 2288 (by decide +kernel))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 2531 782) (Block.part data11_1 0 1026))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2531 782 (by decide +kernel)) (Block.ok.part holds11_1 0 1026 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 2531)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 2531 (by decide +kernel))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.part data10_2 2884 1011)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 2884 1011 (by decide +kernel))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.part data10_2 1037 1847)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 1037 1847 (by decide +kernel))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_1 3265 629) (Block.part data10_2 0 1037))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3265 629 (by decide +kernel)) (Block.ok.part holds10_2 0 1037 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.part data10_1 1838 1427)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1838 1427 (by decide +kernel))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.part data10_1 382 1456)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 382 1456 (by decide +kernel))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 2257 1637) (Block.part data10_1 0 382))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2257 1637 (by decide +kernel)) (Block.ok.part holds10_1 0 382 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2257)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2257 (by decide +kernel))

theorem holds8_8 : Block.ok 20 data8_8 :=
  Block.pass (b := (Block.part data9_6 1602 1888)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 1602 1888 (by decide +kernel))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_5 2470 1020) (Block.part data9_6 0 1602))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2470 1020 (by decide +kernel)) (Block.ok.part holds9_6 0 1602 (by decide +kernel)))

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_4 3034 456) (Block.part data9_5 0 2470))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3034 456 (by decide +kernel)) (Block.ok.part holds9_5 0 2470 (by decide +kernel)))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.part data9_4 264 2770)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 264 2770 (by decide +kernel))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_3 1036 2454) (Block.part data9_4 0 264))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1036 2454 (by decide +kernel)) (Block.ok.part holds9_4 0 264 (by decide +kernel)))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_2 1899 1591) (Block.part data9_3 0 1036))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1899 1591 (by decide +kernel)) (Block.ok.part holds9_3 0 1036 (by decide +kernel)))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 2784 706) (Block.part data9_2 0 1899))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2784 706 (by decide +kernel)) (Block.ok.part holds9_2 0 1899 (by decide +kernel)))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 3379 111) (Block.part data9_1 0 2784))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 3379 111 (by decide +kernel)) (Block.ok.part holds9_1 0 2784 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 3379)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 3379 (by decide +kernel))

theorem holds7_10 : Block.ok 20 data7_10 :=
  Block.pass (b := (Block.part data8_8 1077 2678)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_8 1077 2678 (by decide +kernel))

theorem holds7_9 : Block.ok 20 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_7 1562 2193) (Block.part data8_8 0 1077))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 1562 2193 (by decide +kernel)) (Block.ok.part holds8_8 0 1077 (by decide +kernel)))

theorem holds7_8 : Block.ok 20 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_6 1923 1831) (Block.part data8_7 0 1562))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 1923 1831 (by decide +kernel)) (Block.ok.part holds8_7 0 1562 (by decide +kernel)))

theorem holds7_7 : Block.ok 20 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_5 2507 1248) (Block.part data8_6 0 1923))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2507 1248 (by decide +kernel)) (Block.ok.part holds8_6 0 1923 (by decide +kernel)))

theorem holds7_6 : Block.ok 20 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_4 3310 444) (Block.part data8_5 0 2507))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 3310 444 (by decide +kernel)) (Block.ok.part holds8_5 0 2507 (by decide +kernel)))

theorem holds7_5 : Block.ok 20 data7_5 :=
  Block.pass (b := (Block.part data8_4 193 3117)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_4 193 3117 (by decide +kernel))

theorem holds7_4 : Block.ok 20 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 786 2969) (Block.part data8_4 0 193))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 786 2969 (by decide +kernel)) (Block.ok.part holds8_4 0 193 (by decide +kernel)))

theorem holds7_3 : Block.ok 20 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 1566 2188) (Block.part data8_3 0 786))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 1566 2188 (by decide +kernel)) (Block.ok.part holds8_3 0 786 (by decide +kernel)))

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 2450 1305) (Block.part data8_2 0 1566))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2450 1305 (by decide +kernel)) (Block.ok.part holds8_2 0 1566 (by decide +kernel)))

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3280 474) (Block.part data8_1 0 2450))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3280 474 (by decide +kernel)) (Block.ok.part holds8_1 0 2450 (by decide +kernel)))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3280)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3280 (by decide +kernel))

theorem holds6_10 : Block.ok 20 data6_10 :=
  Block.pass (b := (Block.part data7_10 1103 2656)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_10 1103 2656 (by decide +kernel))

theorem holds6_9 : Block.ok 20 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_9 1541 2217) (Block.part data7_10 0 1103))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 1541 2217 (by decide +kernel)) (Block.ok.part holds7_10 0 1103 (by decide +kernel)))

theorem holds6_8 : Block.ok 20 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_8 1596 2162) (Block.part data7_9 0 1541))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 1596 2162 (by decide +kernel)) (Block.ok.part holds7_9 0 1541 (by decide +kernel)))

theorem holds6_7 : Block.ok 20 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_7 1286 2472) (Block.part data7_8 0 1596))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 1286 2472 (by decide +kernel)) (Block.ok.part holds7_8 0 1596 (by decide +kernel)))

theorem holds6_6 : Block.ok 20 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_6 1065 2693) (Block.part data7_7 0 1286))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 1065 2693 (by decide +kernel)) (Block.ok.part holds7_7 0 1286 (by decide +kernel)))

theorem holds6_5 : Block.ok 20 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_5 700 3058) (Block.part data7_6 0 1065))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 700 3058 (by decide +kernel)) (Block.ok.part holds7_6 0 1065 (by decide +kernel)))

theorem holds6_4 : Block.ok 20 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 485 3273) (Block.part data7_5 0 700))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 485 3273 (by decide +kernel)) (Block.ok.part holds7_5 0 700 (by decide +kernel)))
