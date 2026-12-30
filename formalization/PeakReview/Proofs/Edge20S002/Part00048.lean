module

public import PeakReview.Proofs.Edge20S002.Part00041

/-! Terminal root 20. The kernel checks every transition on 162,065 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds12_16 : Block.ok 20 data12_16 :=
  Block.pass (b := (Block.add (Block.part data13_18 1734 2269) (Block.part data13_19 0 2360))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_18 1734 2269 (by decide +kernel)) (Block.ok.part holds13_19 0 2360 (by decide +kernel)))

theorem holds12_15 : Block.ok 20 data12_15 :=
  Block.pass (b := (Block.add (Block.part data13_17 1154 2849) (Block.part data13_18 0 1734))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_17 1154 2849 (by decide +kernel)) (Block.ok.part holds13_18 0 1734 (by decide +kernel)))

theorem holds12_14 : Block.ok 20 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_16 559 3444) (Block.part data13_17 0 1154))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 559 3444 (by decide +kernel)) (Block.ok.part holds13_17 0 1154 (by decide +kernel)))

theorem holds12_13 : Block.ok 20 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_14 3993 10) (Block.add data13_15 (Block.part data13_16 0 559)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 3993 10 (by decide +kernel)) (Block.ok.add holds13_15 (Block.ok.part holds13_16 0 559 (by decide +kernel))))

theorem holds12_12 : Block.ok 20 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_13 3402 601) (Block.part data13_14 0 3993))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 3402 601 (by decide +kernel)) (Block.ok.part holds13_14 0 3993 (by decide +kernel)))

theorem holds12_11 : Block.ok 20 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_12 2872 1131) (Block.part data13_13 0 3402))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 2872 1131 (by decide +kernel)) (Block.ok.part holds13_13 0 3402 (by decide +kernel)))

theorem holds12_10 : Block.ok 20 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_11 2358 1646) (Block.part data13_12 0 2872))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 2358 1646 (by decide +kernel)) (Block.ok.part holds13_12 0 2872 (by decide +kernel)))

theorem holds12_9 : Block.ok 20 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_10 1732 2271) (Block.part data13_11 0 2358))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 1732 2271 (by decide +kernel)) (Block.ok.part holds13_11 0 2358 (by decide +kernel)))

theorem holds12_8 : Block.ok 20 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_9 1107 2896) (Block.part data13_10 0 1732))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 1107 2896 (by decide +kernel)) (Block.ok.part holds13_10 0 1732 (by decide +kernel)))

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 469 3534) (Block.part data13_9 0 1107))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 469 3534 (by decide +kernel)) (Block.ok.part holds13_9 0 1107 (by decide +kernel)))

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_6 3867 136) (Block.add data13_7 (Block.part data13_8 0 469)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 3867 136 (by decide +kernel)) (Block.ok.add holds13_7 (Block.ok.part holds13_8 0 469 (by decide +kernel))))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 3241 762) (Block.part data13_6 0 3867))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 3241 762 (by decide +kernel)) (Block.ok.part holds13_6 0 3867 (by decide +kernel)))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 2588 1415) (Block.part data13_5 0 3241))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 2588 1415 (by decide +kernel)) (Block.ok.part holds13_5 0 3241 (by decide +kernel)))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 1954 2049) (Block.part data13_4 0 2588))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 1954 2049 (by decide +kernel)) (Block.ok.part holds13_4 0 2588 (by decide +kernel)))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1322 2681) (Block.part data13_3 0 1954))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1322 2681 (by decide +kernel)) (Block.ok.part holds13_3 0 1954 (by decide +kernel)))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 618 3385) (Block.part data13_2 0 1322))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 618 3385 (by decide +kernel)) (Block.ok.part holds13_2 0 1322 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 618))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 618 (by decide +kernel)))

theorem holds11_18 : Block.ok 20 data11_18 :=
  Block.pass (b := (Block.add (Block.part data12_18 3617 225) data12_19)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_18 3617 225 (by decide +kernel)) holds12_19)

theorem holds11_17 : Block.ok 20 data11_17 :=
  Block.pass (b := (Block.add (Block.part data12_17 3384 458) (Block.part data12_18 0 3617))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_17 3384 458 (by decide +kernel)) (Block.ok.part holds12_18 0 3617 (by decide +kernel)))

theorem holds11_16 : Block.ok 20 data11_16 :=
  Block.pass (b := (Block.add (Block.part data12_16 3249 592) (Block.part data12_17 0 3384))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_16 3249 592 (by decide +kernel)) (Block.ok.part holds12_17 0 3384 (by decide +kernel)))

theorem holds11_15 : Block.ok 20 data11_15 :=
  Block.pass (b := (Block.add (Block.part data12_15 3040 802) (Block.part data12_16 0 3249))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_15 3040 802 (by decide +kernel)) (Block.ok.part holds12_16 0 3249 (by decide +kernel)))

theorem holds11_14 : Block.ok 20 data11_14 :=
  Block.pass (b := (Block.add (Block.part data12_14 2739 1103) (Block.part data12_15 0 3040))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_14 2739 1103 (by decide +kernel)) (Block.ok.part holds12_15 0 3040 (by decide +kernel)))

theorem holds11_13 : Block.ok 20 data11_13 :=
  Block.pass (b := (Block.add (Block.part data12_13 2436 1405) (Block.part data12_14 0 2739))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 2436 1405 (by decide +kernel)) (Block.ok.part holds12_14 0 2739 (by decide +kernel)))

theorem holds11_12 : Block.ok 20 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_12 2090 1752) (Block.part data12_13 0 2436))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 2090 1752 (by decide +kernel)) (Block.ok.part holds12_13 0 2436 (by decide +kernel)))

theorem holds11_11 : Block.ok 20 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_11 1784 2058) (Block.part data12_12 0 2090))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 1784 2058 (by decide +kernel)) (Block.ok.part holds12_12 0 2090 (by decide +kernel)))

theorem holds11_10 : Block.ok 20 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_10 1607 2234) (Block.part data12_11 0 1784))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 1607 2234 (by decide +kernel)) (Block.ok.part holds12_11 0 1784 (by decide +kernel)))

theorem holds11_9 : Block.ok 20 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_9 1644 2198) (Block.part data12_10 0 1607))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 1644 2198 (by decide +kernel)) (Block.ok.part holds12_10 0 1607 (by decide +kernel)))

theorem holds11_8 : Block.ok 20 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_8 1559 2283) (Block.part data12_9 0 1644))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 1559 2283 (by decide +kernel)) (Block.ok.part holds12_9 0 1644 (by decide +kernel)))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_7 1463 2379) (Block.part data12_8 0 1559))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 1463 2379 (by decide +kernel)) (Block.ok.part holds12_8 0 1559 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 1374 2467) (Block.part data12_7 0 1463))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 1374 2467 (by decide +kernel)) (Block.ok.part holds12_7 0 1463 (by decide +kernel)))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 1269 2573) (Block.part data12_6 0 1374))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 1269 2573 (by decide +kernel)) (Block.ok.part holds12_6 0 1374 (by decide +kernel)))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 1109 2733) (Block.part data12_5 0 1269))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 1109 2733 (by decide +kernel)) (Block.ok.part holds12_5 0 1269 (by decide +kernel)))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 844 2997) (Block.part data12_4 0 1109))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 844 2997 (by decide +kernel)) (Block.ok.part holds12_4 0 1109 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 630 3212) (Block.part data12_3 0 844))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 630 3212 (by decide +kernel)) (Block.ok.part holds12_3 0 844 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 360 3482) (Block.part data12_2 0 630))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 360 3482 (by decide +kernel)) (Block.ok.part holds12_2 0 630 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 360))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 360 (by decide +kernel)))

theorem holds10_19 : Block.ok 20 data10_19 :=
  Block.pass (b := (Block.part data11_18 346 3523)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_18 346 3523 (by decide +kernel))

theorem holds10_18 : Block.ok 20 data10_18 :=
  Block.pass (b := (Block.add (Block.part data11_17 644 3225) (Block.part data11_18 0 346))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_17 644 3225 (by decide +kernel)) (Block.ok.part holds11_18 0 346 (by decide +kernel)))

theorem holds10_17 : Block.ok 20 data10_17 :=
  Block.pass (b := (Block.add (Block.part data11_16 867 3001) (Block.part data11_17 0 644))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_16 867 3001 (by decide +kernel)) (Block.ok.part holds11_17 0 644 (by decide +kernel)))

theorem holds10_16 : Block.ok 20 data10_16 :=
  Block.pass (b := (Block.add (Block.part data11_15 1162 2707) (Block.part data11_16 0 867))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_15 1162 2707 (by decide +kernel)) (Block.ok.part holds11_16 0 867 (by decide +kernel)))

theorem holds10_15 : Block.ok 20 data10_15 :=
  Block.pass (b := (Block.add (Block.part data11_14 1251 2617) (Block.part data11_15 0 1162))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_14 1251 2617 (by decide +kernel)) (Block.ok.part holds11_15 0 1162 (by decide +kernel)))

theorem holds10_14 : Block.ok 20 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_13 1598 2271) (Block.part data11_14 0 1251))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_13 1598 2271 (by decide +kernel)) (Block.ok.part holds11_14 0 1251 (by decide +kernel)))
