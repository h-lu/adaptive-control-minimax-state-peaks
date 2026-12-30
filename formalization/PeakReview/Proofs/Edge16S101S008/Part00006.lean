module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S101S008.Data

/-! Terminal root 16. The kernel checks every transition on 164,616 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S008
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

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.part data17_0 1033 709)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 1033 709 (by decide +kernel))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 1033)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 1033 (by decide +kernel))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.part data16_1 1593 1378)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_1 1593 1378 (by decide +kernel))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.part data16_1 48 1545)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_1 48 1545 (by decide +kernel))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_0 1353 1617) (Block.part data16_1 0 48))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_0 1353 1617 (by decide +kernel)) (Block.ok.part holds16_1 0 48 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.part data16_0 0 1353)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 0 1353 (by decide +kernel))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.part data15_3 1439 2276)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_3 1439 2276 (by decide +kernel))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_2 2879 835) (Block.part data15_3 0 1439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2879 835 (by decide +kernel)) (Block.ok.part holds15_3 0 1439 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.part data15_2 114 2765)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_2 114 2765 (by decide +kernel))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_1 1336 2378) (Block.part data15_2 0 114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1336 2378 (by decide +kernel)) (Block.ok.part holds15_2 0 114 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_0 2157 1557) (Block.part data15_1 0 1336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_0 2157 1557 (by decide +kernel)) (Block.ok.part holds15_1 0 1336 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.part data15_0 0 2157)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 0 2157 (by decide +kernel))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.part data14_5 735 3069)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_5 735 3069 (by decide +kernel))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_4 1625 2178) (Block.part data14_5 0 735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 1625 2178 (by decide +kernel)) (Block.ok.part holds14_5 0 735 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_3 2504 1300) (Block.part data14_4 0 1625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 2504 1300 (by decide +kernel)) (Block.ok.part holds14_4 0 1625 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_2 3107 696) (Block.part data14_3 0 2504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 3107 696 (by decide +kernel)) (Block.ok.part holds14_3 0 2504 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.part data14_2 433 2674)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_2 433 2674 (by decide +kernel))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_1 1109 2695) (Block.part data14_2 0 433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1109 2695 (by decide +kernel)) (Block.ok.part holds14_2 0 433 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_0 1992 1811) (Block.part data14_1 0 1109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_0 1992 1811 (by decide +kernel)) (Block.ok.part holds14_1 0 1109 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 1992)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 1992 (by decide +kernel))

theorem holds12_11 : Block.ok 16 data12_11 :=
  Block.pass (b := (Block.part data13_7 1174 2664)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_7 1174 2664 (by decide +kernel))

theorem holds12_10 : Block.ok 16 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_6 2313 1525) (Block.part data13_7 0 1174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 2313 1525 (by decide +kernel)) (Block.ok.part holds13_7 0 1174 (by decide +kernel)))

theorem holds12_9 : Block.ok 16 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_5 3324 514) (Block.part data13_6 0 2313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 3324 514 (by decide +kernel)) (Block.ok.part holds13_6 0 2313 (by decide +kernel)))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.part data13_5 964 2360)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_5 964 2360 (by decide +kernel))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_4 2173 1665) (Block.part data13_5 0 964))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 2173 1665 (by decide +kernel)) (Block.ok.part holds13_5 0 964 (by decide +kernel)))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_3 3517 321) (Block.part data13_4 0 2173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 3517 321 (by decide +kernel)) (Block.ok.part holds13_4 0 2173 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.part data13_3 1005 2512)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_3 1005 2512 (by decide +kernel))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_2 2338 1500) (Block.part data13_3 0 1005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 2338 1500 (by decide +kernel)) (Block.ok.part holds13_3 0 1005 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_1 3433 405) (Block.part data13_2 0 2338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 3433 405 (by decide +kernel)) (Block.ok.part holds13_2 0 2338 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.part data13_1 816 2617)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_1 816 2617 (by decide +kernel))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_0 2388 1449) (Block.part data13_1 0 816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 2388 1449 (by decide +kernel)) (Block.ok.part holds13_1 0 816 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 2388)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 2388 (by decide +kernel))

theorem holds11_17 : Block.ok 16 data11_17 :=
  Block.pass (b := (Block.part data12_11 1070 2948)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_11 1070 2948 (by decide +kernel))

theorem holds11_16 : Block.ok 16 data11_16 :=
  Block.pass (b := (Block.add (Block.part data12_10 2052 1966) (Block.part data12_11 0 1070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 2052 1966 (by decide +kernel)) (Block.ok.part holds12_11 0 1070 (by decide +kernel)))

theorem holds11_15 : Block.ok 16 data11_15 :=
  Block.pass (b := (Block.add (Block.part data12_9 2924 1094) (Block.part data12_10 0 2052))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 2924 1094 (by decide +kernel)) (Block.ok.part holds12_10 0 2052 (by decide +kernel)))

theorem holds11_14 : Block.ok 16 data11_14 :=
  Block.pass (b := (Block.add (Block.part data12_8 3943 74) (Block.part data12_9 0 2924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 3943 74 (by decide +kernel)) (Block.ok.part holds12_9 0 2924 (by decide +kernel)))

theorem holds11_13 : Block.ok 16 data11_13 :=
  Block.pass (b := (Block.part data12_8 1081 2862)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_8 1081 2862 (by decide +kernel))

theorem holds11_12 : Block.ok 16 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_7 2258 1760) (Block.part data12_8 0 1081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 2258 1760 (by decide +kernel)) (Block.ok.part holds12_8 0 1081 (by decide +kernel)))

theorem holds11_11 : Block.ok 16 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_6 3538 480) (Block.part data12_7 0 2258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 3538 480 (by decide +kernel)) (Block.ok.part holds12_7 0 2258 (by decide +kernel)))

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.part data12_6 974 2564)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_6 974 2564 (by decide +kernel))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_5 2562 1456) (Block.part data12_6 0 974))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 2562 1456 (by decide +kernel)) (Block.ok.part holds12_6 0 974 (by decide +kernel)))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.part data12_5 179 2383)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_5 179 2383 (by decide +kernel))
