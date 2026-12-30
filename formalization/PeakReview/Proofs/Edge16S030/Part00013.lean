module

public import PeakReview.Proofs.Edge16S030.Part00006

/-! Terminal root 16. The kernel checks every transition on 157,603 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S030
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 2558 1212) (Block.part data17_2 0 2381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 2558 1212 (by decide +kernel)) (Block.ok.part holds17_2 0 2381 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3040 730) (Block.part data17_1 0 2558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3040 730 (by decide +kernel)) (Block.ok.part holds17_1 0 2558 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3040)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3040 (by decide +kernel))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 2508 1020) data16_6)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 2508 1020 (by decide +kernel)) holds16_6)

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 1531 1997) (Block.part data16_5 0 2508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1531 1997 (by decide +kernel)) (Block.ok.part holds16_5 0 2508 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 745 2783) (Block.part data16_4 0 1531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 745 2783 (by decide +kernel)) (Block.ok.part holds16_4 0 1531 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 343 3185) (Block.part data16_3 0 745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 343 3185 (by decide +kernel)) (Block.ok.part holds16_3 0 745 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 25 3503) (Block.part data16_2 0 343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 25 3503 (by decide +kernel)) (Block.ok.part holds16_2 0 343 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 25))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 25 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 2741 952) data15_5)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 2741 952 (by decide +kernel)) holds15_5)

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 1636 2057) (Block.part data15_4 0 2741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 1636 2057 (by decide +kernel)) (Block.ok.part holds15_4 0 2741 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 918 2775) (Block.part data15_3 0 1636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 918 2775 (by decide +kernel)) (Block.ok.part holds15_3 0 1636 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 399 3294) (Block.part data15_2 0 918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 399 3294 (by decide +kernel)) (Block.ok.part holds15_2 0 918 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 399 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_3 3721 44) data14_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 3721 44 (by decide +kernel)) holds14_4)

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_2 3656 109) (Block.part data14_3 0 3721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 3656 109 (by decide +kernel)) (Block.ok.part holds14_3 0 3721 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_1 3675 90) (Block.part data14_2 0 3656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 3675 90 (by decide +kernel)) (Block.ok.part holds14_2 0 3656 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_0 3622 143) (Block.part data14_1 0 3675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_0 3622 143 (by decide +kernel)) (Block.ok.part holds14_1 0 3675 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 3622)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 3622 (by decide +kernel))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2425 815) data13_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2425 815 (by decide +kernel)) holds13_4)

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1568 1672) (Block.part data13_3 0 2425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1568 1672 (by decide +kernel)) (Block.ok.part holds13_3 0 2425 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 769 2471) (Block.part data13_2 0 1568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 769 2471 (by decide +kernel)) (Block.ok.part holds13_2 0 1568 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 769))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 769 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.part data12_3 1074 2731)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_3 1074 2731 (by decide +kernel))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_2 1982 1822) (Block.part data12_3 0 1074))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 1982 1822 (by decide +kernel)) (Block.ok.part holds12_3 0 1074 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_1 2681 1123) (Block.part data12_2 0 1982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 2681 1123 (by decide +kernel)) (Block.ok.part holds12_2 0 1982 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 3246 558) (Block.part data12_1 0 2681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 3246 558 (by decide +kernel)) (Block.ok.part holds12_1 0 2681 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 3246)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 3246 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_3 3383 67) data11_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3383 67 (by decide +kernel)) holds11_4)

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_2 3304 147) (Block.part data11_3 0 3383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 3304 147 (by decide +kernel)) (Block.ok.part holds11_3 0 3383 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 3307 143) (Block.part data11_2 0 3304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3307 143 (by decide +kernel)) (Block.ok.part holds11_2 0 3304 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_1 14 3293)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 14 3293 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 14))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 14 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 2577 1086) data10_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 2577 1086 (by decide +kernel)) holds10_4)

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 1573 2091) (Block.part data10_3 0 2577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 1573 2091 (by decide +kernel)) (Block.ok.part holds10_3 0 2577 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 669 2994) (Block.part data10_2 0 1573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 669 2994 (by decide +kernel)) (Block.ok.part holds10_2 0 1573 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 669 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 2689 1238) data9_3)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2689 1238 (by decide +kernel)) holds9_3)

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 1303 2624) (Block.part data9_2 0 2689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1303 2624 (by decide +kernel)) (Block.ok.part holds9_2 0 2689 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 1303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 1303 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 4001 12) data8_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 4001 12 (by decide +kernel)) holds8_2)

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3981 32) (Block.part data8_1 0 4001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3981 32 (by decide +kernel)) (Block.ok.part holds8_1 0 4001 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3981)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3981 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 1449 1359) data7_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1449 1359 (by decide +kernel)) holds7_2)
