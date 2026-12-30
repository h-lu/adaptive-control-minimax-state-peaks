module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S041.Data

/-! Terminal root 16. The kernel checks every transition on 161,310 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S041
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := data28_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds28_0

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := data27_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds27_0

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := data26_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds26_0

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.part data25_0 1094 916)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 1094 916 (by decide +kernel))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1094)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1094 (by decide +kernel))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.part data24_1 803 2006)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 803 2006 (by decide +kernel))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 1480 1329) (Block.part data24_1 0 803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 1480 1329 (by decide +kernel)) (Block.ok.part holds24_1 0 803 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 1480)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 1480 (by decide +kernel))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.part data23_2 621 2838)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 621 2838 (by decide +kernel))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 1275 2184) (Block.part data23_2 0 621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1275 2184 (by decide +kernel)) (Block.ok.part holds23_2 0 621 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2252 1207) (Block.part data23_1 0 1275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2252 1207 (by decide +kernel)) (Block.ok.part holds23_1 0 1275 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2252)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2252 (by decide +kernel))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.part data22_3 1518 2414)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 1518 2414 (by decide +kernel))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_2 3137 794) (Block.part data22_3 0 1518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3137 794 (by decide +kernel)) (Block.ok.part holds22_3 0 1518 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.part data22_2 658 2479)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 658 2479 (by decide +kernel))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 2184 1748) (Block.part data22_2 0 658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2184 1748 (by decide +kernel)) (Block.ok.part holds22_2 0 658 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 9 2175)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 9 2175 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 1952 1979) (Block.part data22_1 0 9))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 1952 1979 (by decide +kernel)) (Block.ok.part holds22_1 0 9 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 1952)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 1952 (by decide +kernel))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.part data21_6 1620 2135)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_6 1620 2135 (by decide +kernel))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_5 3173 581) (Block.part data21_6 0 1620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3173 581 (by decide +kernel)) (Block.ok.part holds21_6 0 1620 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.part data21_5 841 2332)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 841 2332 (by decide +kernel))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_4 2242 1513) (Block.part data21_5 0 841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2242 1513 (by decide +kernel)) (Block.ok.part holds21_5 0 841 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_3 3570 184) (Block.part data21_4 0 2242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3570 184 (by decide +kernel)) (Block.ok.part holds21_4 0 2242 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.part data21_3 1066 2504)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 1066 2504 (by decide +kernel))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 2401 1354) (Block.part data21_3 0 1066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2401 1354 (by decide +kernel)) (Block.ok.part holds21_3 0 1066 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_1 3647 107) (Block.part data21_2 0 2401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3647 107 (by decide +kernel)) (Block.ok.part holds21_2 0 2401 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.part data21_1 1213 2434)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 1213 2434 (by decide +kernel))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2432 1322) (Block.part data21_1 0 1213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2432 1322 (by decide +kernel)) (Block.ok.part holds21_1 0 1213 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2432)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2432 (by decide +kernel))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.part data20_10 647 3088)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_10 647 3088 (by decide +kernel))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_9 1292 2442) (Block.part data20_10 0 647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 1292 2442 (by decide +kernel)) (Block.ok.part holds20_10 0 647 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_8 1873 1861) (Block.part data20_9 0 1292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1873 1861 (by decide +kernel)) (Block.ok.part holds20_9 0 1292 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_7 2482 1252) (Block.part data20_8 0 1873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2482 1252 (by decide +kernel)) (Block.ok.part holds20_8 0 1873 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_6 3107 627) (Block.part data20_7 0 2482))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 3107 627 (by decide +kernel)) (Block.ok.part holds20_7 0 2482 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_5 3638 96) (Block.part data20_6 0 3107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 3638 96 (by decide +kernel)) (Block.ok.part holds20_6 0 3107 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.part data20_5 563 3075)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_5 563 3075 (by decide +kernel))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 906 2828) (Block.part data20_5 0 563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 906 2828 (by decide +kernel)) (Block.ok.part holds20_5 0 563 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 1286 2448) (Block.part data20_4 0 906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1286 2448 (by decide +kernel)) (Block.ok.part holds20_4 0 906 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 1766 1968) (Block.part data20_3 0 1286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1766 1968 (by decide +kernel)) (Block.ok.part holds20_3 0 1286 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 2400 1334) (Block.part data20_2 0 1766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 2400 1334 (by decide +kernel)) (Block.ok.part holds20_2 0 1766 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3198 536) (Block.part data20_1 0 2400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3198 536 (by decide +kernel)) (Block.ok.part holds20_1 0 2400 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3198)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3198 (by decide +kernel))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.part data19_12 590 3416)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_12 590 3416 (by decide +kernel))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_11 1281 2725) (Block.part data19_12 0 590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1281 2725 (by decide +kernel)) (Block.ok.part holds19_12 0 590 (by decide +kernel)))
