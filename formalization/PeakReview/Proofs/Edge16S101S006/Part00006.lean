module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S101S006.Data

/-! Terminal root 16. The kernel checks every transition on 156,302 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := data18_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds18_0

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := data17_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds17_0

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.part data16_0 1036 973)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 1036 973 (by decide +kernel))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.part data16_0 0 1036)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 0 1036 (by decide +kernel))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.part data15_1 1299 1575)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_1 1299 1575 (by decide +kernel))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_0 1847 1027) (Block.part data15_1 0 1299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_0 1847 1027 (by decide +kernel)) (Block.ok.part holds15_1 0 1299 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.part data15_0 0 1847)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 0 1847 (by decide +kernel))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.part data14_2 1021 2158)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_2 1021 2158 (by decide +kernel))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_1 2258 921) (Block.part data14_2 0 1021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 2258 921 (by decide +kernel)) (Block.ok.part holds14_2 0 1021 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_0 2449 730) (Block.part data14_1 0 2258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_0 2449 730 (by decide +kernel)) (Block.ok.part holds14_1 0 2258 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 2449)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 2449 (by decide +kernel))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.part data13_3 1581 2035)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_3 1581 2035 (by decide +kernel))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_2 3009 606) (Block.part data13_3 0 1581))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 3009 606 (by decide +kernel)) (Block.ok.part holds13_3 0 1581 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.part data13_2 1001 2008)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_2 1001 2008 (by decide +kernel))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_1 2635 981) (Block.part data13_2 0 1001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 2635 981 (by decide +kernel)) (Block.ok.part holds13_2 0 1001 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.part data13_1 197 2438)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_1 197 2438 (by decide +kernel))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_0 1797 1818) (Block.part data13_1 0 197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 1797 1818 (by decide +kernel)) (Block.ok.part holds13_1 0 197 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 1797)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 1797 (by decide +kernel))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.part data12_6 1658 1880)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_6 1658 1880 (by decide +kernel))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_5 2472 1066) (Block.part data12_6 0 1658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 2472 1066 (by decide +kernel)) (Block.ok.part holds12_6 0 1658 (by decide +kernel)))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.part data12_5 171 2301)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_5 171 2301 (by decide +kernel))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_4 1272 2265) (Block.part data12_5 0 171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 1272 2265 (by decide +kernel)) (Block.ok.part holds12_5 0 171 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_3 2384 1154) (Block.part data12_4 0 1272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2384 1154 (by decide +kernel)) (Block.ok.part holds12_4 0 1272 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_2 3179 358) (Block.part data12_3 0 2384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 3179 358 (by decide +kernel)) (Block.ok.part holds12_3 0 2384 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.part data12_2 28 3151)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_2 28 3151 (by decide +kernel))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_1 1063 2475) (Block.part data12_2 0 28))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 1063 2475 (by decide +kernel)) (Block.ok.part holds12_2 0 28 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 2028 1509) (Block.part data12_1 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 2028 1509 (by decide +kernel)) (Block.ok.part holds12_1 0 1063 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 2028)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 2028 (by decide +kernel))

theorem holds10_15 : Block.ok 16 data10_15 :=
  Block.pass (b := (Block.part data11_9 1728 2126)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_9 1728 2126 (by decide +kernel))

theorem holds10_14 : Block.ok 16 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_8 3349 504) (Block.part data11_9 0 1728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 3349 504 (by decide +kernel)) (Block.ok.part holds11_9 0 1728 (by decide +kernel)))

theorem holds10_13 : Block.ok 16 data10_13 :=
  Block.pass (b := (Block.part data11_8 827 2522)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_8 827 2522 (by decide +kernel))

theorem holds10_12 : Block.ok 16 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_7 2383 1470) (Block.part data11_8 0 827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 2383 1470 (by decide +kernel)) (Block.ok.part holds11_8 0 827 (by decide +kernel)))

theorem holds10_11 : Block.ok 16 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_6 3845 9) (Block.part data11_7 0 2383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 3845 9 (by decide +kernel)) (Block.ok.part holds11_7 0 2383 (by decide +kernel)))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.part data11_6 1464 2381)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_6 1464 2381 (by decide +kernel))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_5 3060 793) (Block.part data11_6 0 1464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 3060 793 (by decide +kernel)) (Block.ok.part holds11_6 0 1464 (by decide +kernel)))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.part data11_5 835 2225)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_5 835 2225 (by decide +kernel))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_4 2491 1362) (Block.part data11_5 0 835))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 2491 1362 (by decide +kernel)) (Block.ok.part holds11_5 0 835 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_3 3742 112) (Block.part data11_4 0 2491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3742 112 (by decide +kernel)) (Block.ok.part holds11_4 0 2491 (by decide +kernel)))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.part data11_3 1022 2720)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 1022 2720 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_2 2558 1295) (Block.part data11_3 0 1022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 2558 1295 (by decide +kernel)) (Block.ok.part holds11_3 0 1022 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 3682 171) (Block.part data11_2 0 2558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3682 171 (by decide +kernel)) (Block.ok.part holds11_2 0 2558 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 917 2765)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 917 2765 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 2208 1645) (Block.part data11_1 0 917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2208 1645 (by decide +kernel)) (Block.ok.part holds11_1 0 917 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 2208)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 2208 (by decide +kernel))
