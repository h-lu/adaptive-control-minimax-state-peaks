module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S020.Data

/-! Terminal root 20. The kernel checks every transition on 158,885 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S020
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds28_0 : Block.ok 20 data28_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds27_0 : Block.ok 20 data27_0 :=
  Block.pass (b := data28_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds28_0

theorem holds26_0 : Block.ok 20 data26_0 :=
  Block.pass (b := data27_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds27_0

theorem holds25_0 : Block.ok 20 data25_0 :=
  Block.pass (b := data26_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds26_0

theorem holds24_0 : Block.ok 20 data24_0 :=
  Block.pass (b := data25_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds25_0

theorem holds23_1 : Block.ok 20 data23_1 :=
  Block.pass (b := (Block.part data24_0 1734 1881)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 1734 1881 (by decide +kernel))

theorem holds23_0 : Block.ok 20 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 1734)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 1734 (by decide +kernel))

theorem holds22_3 : Block.ok 20 data22_3 :=
  Block.pass (b := (Block.part data23_1 1711 2190)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 1711 2190 (by decide +kernel))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_0 3567 333) (Block.part data23_1 0 1711))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3567 333 (by decide +kernel)) (Block.ok.part holds23_1 0 1711 (by decide +kernel)))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.part data23_0 1663 1904)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 1663 1904 (by decide +kernel))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 1663)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 1663 (by decide +kernel))

theorem holds21_6 : Block.ok 20 data21_6 :=
  Block.pass (b := (Block.part data22_3 1420 2483)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 1420 2483 (by decide +kernel))

theorem holds21_5 : Block.ok 20 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_2 3368 534) (Block.part data22_3 0 1420))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3368 534 (by decide +kernel)) (Block.ok.part holds22_3 0 1420 (by decide +kernel)))

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.part data22_2 973 2395)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 973 2395 (by decide +kernel))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 2501 1401) (Block.part data22_2 0 973))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2501 1401 (by decide +kernel)) (Block.ok.part holds22_2 0 973 (by decide +kernel)))

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.part data22_1 125 2376)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 125 2376 (by decide +kernel))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 1907 1995) (Block.part data22_1 0 125))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 1907 1995 (by decide +kernel)) (Block.ok.part holds22_1 0 125 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 1907)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 1907 (by decide +kernel))

theorem holds20_11 : Block.ok 20 data20_11 :=
  Block.pass (b := (Block.part data21_6 1808 2144)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_6 1808 2144 (by decide +kernel))

theorem holds20_10 : Block.ok 20 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_5 3640 312) (Block.part data21_6 0 1808))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3640 312 (by decide +kernel)) (Block.ok.part holds21_6 0 1808 (by decide +kernel)))

theorem holds20_9 : Block.ok 20 data20_9 :=
  Block.pass (b := (Block.part data21_5 1501 2139)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 1501 2139 (by decide +kernel))

theorem holds20_8 : Block.ok 20 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_4 3304 648) (Block.part data21_5 0 1501))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3304 648 (by decide +kernel)) (Block.ok.part holds21_5 0 1501 (by decide +kernel)))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.part data21_4 1097 2207)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_4 1097 2207 (by decide +kernel))

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_3 2575 1377) (Block.part data21_4 0 1097))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2575 1377 (by decide +kernel)) (Block.ok.part holds21_4 0 1097 (by decide +kernel)))

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.part data21_3 138 2437)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 138 2437 (by decide +kernel))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 1485 2467) (Block.part data21_3 0 138))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1485 2467 (by decide +kernel)) (Block.ok.part holds21_3 0 138 (by decide +kernel)))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_1 2751 1201) (Block.part data21_2 0 1485))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2751 1201 (by decide +kernel)) (Block.ok.part holds21_2 0 1485 (by decide +kernel)))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.part data21_1 252 2499)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 252 2499 (by decide +kernel))

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2124 1827) (Block.part data21_1 0 252))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2124 1827 (by decide +kernel)) (Block.ok.part holds21_1 0 252 (by decide +kernel)))

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2124)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2124 (by decide +kernel))

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.part data20_11 810 2888)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_11 810 2888 (by decide +kernel))

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_10 1342 2355) (Block.part data20_11 0 810))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 1342 2355 (by decide +kernel)) (Block.ok.part holds20_11 0 810 (by decide +kernel)))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_9 1929 1768) (Block.part data20_10 0 1342))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 1929 1768 (by decide +kernel)) (Block.ok.part holds20_10 0 1342 (by decide +kernel)))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_8 2583 1114) (Block.part data20_9 0 1929))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2583 1114 (by decide +kernel)) (Block.ok.part holds20_9 0 1929 (by decide +kernel)))

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_7 3200 497) (Block.part data20_8 0 2583))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 3200 497 (by decide +kernel)) (Block.ok.part holds20_8 0 2583 (by decide +kernel)))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.part data20_7 260 2940)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_7 260 2940 (by decide +kernel))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_6 829 2868) (Block.part data20_7 0 260))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 829 2868 (by decide +kernel)) (Block.ok.part holds20_7 0 260 (by decide +kernel)))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_5 1239 2458) (Block.part data20_6 0 829))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1239 2458 (by decide +kernel)) (Block.ok.part holds20_6 0 829 (by decide +kernel)))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_4 1839 1858) (Block.part data20_5 0 1239))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1839 1858 (by decide +kernel)) (Block.ok.part holds20_5 0 1239 (by decide +kernel)))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_3 2381 1316) (Block.part data20_4 0 1839))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2381 1316 (by decide +kernel)) (Block.ok.part holds20_4 0 1839 (by decide +kernel)))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 2971 726) (Block.part data20_3 0 2381))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2971 726 (by decide +kernel)) (Block.ok.part holds20_3 0 2381 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.part data20_2 48 2923)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_2 48 2923 (by decide +kernel))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 1157 2540) (Block.part data20_2 0 48))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1157 2540 (by decide +kernel)) (Block.ok.part holds20_2 0 48 (by decide +kernel)))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2310 1387) (Block.part data20_1 0 1157))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2310 1387 (by decide +kernel)) (Block.ok.part holds20_1 0 1157 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2310)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2310 (by decide +kernel))
