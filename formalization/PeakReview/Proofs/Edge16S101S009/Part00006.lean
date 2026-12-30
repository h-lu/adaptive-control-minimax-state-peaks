module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S101S009.Data

/-! Terminal root 16. The kernel checks every transition on 162,666 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S009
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

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.part data16_0 2478 1256)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 2478 1256 (by decide +kernel))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.part data16_0 1261 1217)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 1261 1217 (by decide +kernel))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.part data16_0 0 1261)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 0 1261 (by decide +kernel))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.part data15_2 755 2274)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_2 755 2274 (by decide +kernel))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_1 1526 1502) (Block.part data15_2 0 755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1526 1502 (by decide +kernel)) (Block.ok.part holds15_2 0 755 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_0 2485 543) (Block.part data15_1 0 1526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_0 2485 543 (by decide +kernel)) (Block.ok.part holds15_1 0 1526 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.part data15_0 0 2485)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 0 2485 (by decide +kernel))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.part data14_3 446 3129)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_3 446 3129 (by decide +kernel))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_2 1131 2443) (Block.part data14_3 0 446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1131 2443 (by decide +kernel)) (Block.ok.part holds14_3 0 446 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_1 1778 1797) (Block.part data14_2 0 1131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1778 1797 (by decide +kernel)) (Block.ok.part holds14_2 0 1131 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_0 2884 690) (Block.part data14_1 0 1778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_0 2884 690 (by decide +kernel)) (Block.ok.part holds14_1 0 1778 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 2884)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 2884 (by decide +kernel))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.part data13_4 1091 2514)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_4 1091 2514 (by decide +kernel))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_3 2048 1556) (Block.part data13_4 0 1091))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2048 1556 (by decide +kernel)) (Block.ok.part holds13_4 0 1091 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_2 3130 474) (Block.part data13_3 0 2048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 3130 474 (by decide +kernel)) (Block.ok.part holds13_3 0 2048 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.part data13_2 20 3110)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_2 20 3110 (by decide +kernel))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_1 1125 2479) (Block.part data13_2 0 20))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 1125 2479 (by decide +kernel)) (Block.ok.part holds13_2 0 20 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_0 2429 1175) (Block.part data13_1 0 1125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 2429 1175 (by decide +kernel)) (Block.ok.part holds13_1 0 1125 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 2429)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 2429 (by decide +kernel))

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.part data12_6 1398 2606)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_6 1398 2606 (by decide +kernel))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_5 2916 1087) (Block.part data12_6 0 1398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 2916 1087 (by decide +kernel)) (Block.ok.part holds12_6 0 1398 (by decide +kernel)))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.part data12_5 122 2794)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_5 122 2794 (by decide +kernel))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_4 1281 2722) (Block.part data12_5 0 122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 1281 2722 (by decide +kernel)) (Block.ok.part holds12_5 0 122 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_3 2588 1415) (Block.part data12_4 0 1281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2588 1415 (by decide +kernel)) (Block.ok.part holds12_4 0 1281 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_2 3896 107) (Block.part data12_3 0 2588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 3896 107 (by decide +kernel)) (Block.ok.part holds12_3 0 2588 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.part data12_2 1241 2655)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_2 1241 2655 (by decide +kernel))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_1 2728 1275) (Block.part data12_2 0 1241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 2728 1275 (by decide +kernel)) (Block.ok.part holds12_2 0 1241 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_1 497 2231)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 497 2231 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 2283 1720) (Block.part data12_1 0 497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 2283 1720 (by decide +kernel)) (Block.ok.part holds12_1 0 497 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 2283)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 2283 (by decide +kernel))

theorem holds10_15 : Block.ok 16 data10_15 :=
  Block.pass (b := (Block.part data11_10 2031 1767)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_10 2031 1767 (by decide +kernel))

theorem holds10_14 : Block.ok 16 data10_14 :=
  Block.pass (b := (Block.part data11_10 69 1962)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_10 69 1962 (by decide +kernel))

theorem holds10_13 : Block.ok 16 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_9 1769 2029) (Block.part data11_10 0 69))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 1769 2029 (by decide +kernel)) (Block.ok.part holds11_10 0 69 (by decide +kernel)))

theorem holds10_12 : Block.ok 16 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_8 2993 805) (Block.part data11_9 0 1769))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 2993 805 (by decide +kernel)) (Block.ok.part holds11_9 0 1769 (by decide +kernel)))

theorem holds10_11 : Block.ok 16 data10_11 :=
  Block.pass (b := (Block.part data11_8 258 2735)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_8 258 2735 (by decide +kernel))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_7 965 2833) (Block.part data11_8 0 258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 965 2833 (by decide +kernel)) (Block.ok.part holds11_8 0 258 (by decide +kernel)))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_6 1618 2180) (Block.part data11_7 0 965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 1618 2180 (by decide +kernel)) (Block.ok.part holds11_7 0 965 (by decide +kernel)))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_5 2328 1470) (Block.part data11_6 0 1618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 2328 1470 (by decide +kernel)) (Block.ok.part holds11_6 0 1618 (by decide +kernel)))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_4 3190 608) (Block.part data11_5 0 2328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 3190 608 (by decide +kernel)) (Block.ok.part holds11_5 0 2328 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.part data11_4 313 2877)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 313 2877 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_3 1270 2528) (Block.part data11_4 0 313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 1270 2528 (by decide +kernel)) (Block.ok.part holds11_4 0 313 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_2 2379 1419) (Block.part data11_3 0 1270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 2379 1419 (by decide +kernel)) (Block.ok.part holds11_3 0 1270 (by decide +kernel)))
