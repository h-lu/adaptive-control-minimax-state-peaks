module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S110S008.Data

/-! Terminal root 16. The kernel checks every transition on 159,125 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := data17_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds17_0

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.part data16_0 824 549)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 824 549 (by decide +kernel))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.part data16_0 0 824)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 0 824 (by decide +kernel))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.part data15_1 932 1317)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_1 932 1317 (by decide +kernel))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_0 1612 637) (Block.part data15_1 0 932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_0 1612 637 (by decide +kernel)) (Block.ok.part holds15_1 0 932 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.part data15_0 0 1612)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 0 1612 (by decide +kernel))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.part data14_2 808 2563)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_2 808 2563 (by decide +kernel))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_1 1582 1789) (Block.part data14_2 0 808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1582 1789 (by decide +kernel)) (Block.ok.part holds14_2 0 808 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_0 2064 1306) (Block.part data14_1 0 1582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_0 2064 1306 (by decide +kernel)) (Block.ok.part holds14_1 0 1582 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 2064)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 2064 (by decide +kernel))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.part data13_3 1711 2120)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_3 1711 2120 (by decide +kernel))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_2 2594 1237) (Block.part data13_3 0 1711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 2594 1237 (by decide +kernel)) (Block.ok.part holds13_3 0 1711 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.part data13_2 289 2305)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_2 289 2305 (by decide +kernel))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_1 2198 1633) (Block.part data13_2 0 289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 2198 1633 (by decide +kernel)) (Block.ok.part holds13_2 0 289 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.part data13_1 158 2040)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_1 158 2040 (by decide +kernel))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_0 2025 1805) (Block.part data13_1 0 158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 2025 1805 (by decide +kernel)) (Block.ok.part holds13_1 0 158 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 2025)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 2025 (by decide +kernel))

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.part data12_6 1493 2135)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_6 1493 2135 (by decide +kernel))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_5 2741 887) (Block.part data12_6 0 1493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 2741 887 (by decide +kernel)) (Block.ok.part holds12_6 0 1493 (by decide +kernel)))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_4 3611 17) (Block.part data12_5 0 2741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 3611 17 (by decide +kernel)) (Block.ok.part holds12_5 0 2741 (by decide +kernel)))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.part data12_4 776 2835)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_4 776 2835 (by decide +kernel))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_3 1866 1762) (Block.part data12_4 0 776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 1866 1762 (by decide +kernel)) (Block.ok.part holds12_4 0 776 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_2 2950 678) (Block.part data12_3 0 1866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 2950 678 (by decide +kernel)) (Block.ok.part holds12_3 0 1866 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.part data12_2 1009 1941)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_2 1009 1941 (by decide +kernel))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_1 2656 972) (Block.part data12_2 0 1009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 2656 972 (by decide +kernel)) (Block.ok.part holds12_2 0 1009 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_1 542 2114)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 542 2114 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 2129 1499) (Block.part data12_1 0 542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 2129 1499 (by decide +kernel)) (Block.ok.part holds12_1 0 542 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 2129)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 2129 (by decide +kernel))

theorem holds10_16 : Block.ok 16 data10_16 :=
  Block.pass (b := (Block.part data11_10 1596 2164)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_10 1596 2164 (by decide +kernel))

theorem holds10_15 : Block.ok 16 data10_15 :=
  Block.pass (b := (Block.add (Block.part data11_9 3035 725) (Block.part data11_10 0 1596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 3035 725 (by decide +kernel)) (Block.ok.part holds11_10 0 1596 (by decide +kernel)))

theorem holds10_14 : Block.ok 16 data10_14 :=
  Block.pass (b := (Block.part data11_9 650 2385)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_9 650 2385 (by decide +kernel))

theorem holds10_13 : Block.ok 16 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_8 1606 2154) (Block.part data11_9 0 650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 1606 2154 (by decide +kernel)) (Block.ok.part holds11_9 0 650 (by decide +kernel)))

theorem holds10_12 : Block.ok 16 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_7 2455 1305) (Block.part data11_8 0 1606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 2455 1305 (by decide +kernel)) (Block.ok.part holds11_8 0 1606 (by decide +kernel)))

theorem holds10_11 : Block.ok 16 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_6 3630 130) (Block.part data11_7 0 2455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 3630 130 (by decide +kernel)) (Block.ok.part holds11_7 0 2455 (by decide +kernel)))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.part data11_6 1099 2531)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_6 1099 2531 (by decide +kernel))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_5 2226 1534) (Block.part data11_6 0 1099))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 2226 1534 (by decide +kernel)) (Block.ok.part holds11_6 0 1099 (by decide +kernel)))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_4 3480 280) (Block.part data11_5 0 2226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 3480 280 (by decide +kernel)) (Block.ok.part holds11_5 0 2226 (by decide +kernel)))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.part data11_4 1066 2414)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 1066 2414 (by decide +kernel))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_3 2668 1092) (Block.part data11_4 0 1066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 2668 1092 (by decide +kernel)) (Block.ok.part holds11_4 0 1066 (by decide +kernel)))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.part data11_3 351 2317)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 351 2317 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_2 1880 1880) (Block.part data11_3 0 351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 1880 1880 (by decide +kernel)) (Block.ok.part holds11_3 0 351 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 3432 328) (Block.part data11_2 0 1880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3432 328 (by decide +kernel)) (Block.ok.part holds11_2 0 1880 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 1172 2260)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 1172 2260 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 2393 1366) (Block.part data11_1 0 1172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2393 1366 (by decide +kernel)) (Block.ok.part holds11_1 0 1172 (by decide +kernel)))
