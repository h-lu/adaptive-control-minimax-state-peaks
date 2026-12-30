module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S000.Data

/-! Terminal root 20. The kernel checks every transition on 162,787 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S000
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

theorem holds25_1 : Block.ok 20 data25_1 :=
  Block.pass (b := (Block.part data26_0 1050 1458)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 1050 1458 (by decide +kernel))

theorem holds25_0 : Block.ok 20 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1050)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1050 (by decide +kernel))

theorem holds24_2 : Block.ok 20 data24_2 :=
  Block.pass (b := (Block.part data25_1 608 2534)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_1 608 2534 (by decide +kernel))

theorem holds24_1 : Block.ok 20 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 1654 1487) (Block.part data25_1 0 608))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 1654 1487 (by decide +kernel)) (Block.ok.part holds25_1 0 608 (by decide +kernel)))

theorem holds24_0 : Block.ok 20 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1654)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1654 (by decide +kernel))

theorem holds23_4 : Block.ok 20 data23_4 :=
  Block.pass (b := (Block.part data24_2 1361 2431)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_2 1361 2431 (by decide +kernel))

theorem holds23_3 : Block.ok 20 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_1 2651 1141) (Block.part data24_2 0 1361))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 2651 1141 (by decide +kernel)) (Block.ok.part holds24_2 0 1361 (by decide +kernel)))

theorem holds23_2 : Block.ok 20 data23_2 :=
  Block.pass (b := (Block.part data24_1 437 2214)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 437 2214 (by decide +kernel))

theorem holds23_1 : Block.ok 20 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 1722 2070) (Block.part data24_1 0 437))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 1722 2070 (by decide +kernel)) (Block.ok.part holds24_1 0 437 (by decide +kernel)))

theorem holds23_0 : Block.ok 20 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 1722)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 1722 (by decide +kernel))

theorem holds22_6 : Block.ok 20 data22_6 :=
  Block.pass (b := (Block.part data23_4 592 2955)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_4 592 2955 (by decide +kernel))

theorem holds22_5 : Block.ok 20 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 1530 2017) (Block.part data23_4 0 592))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 1530 2017 (by decide +kernel)) (Block.ok.part holds23_4 0 592 (by decide +kernel)))

theorem holds22_4 : Block.ok 20 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 2387 1159) (Block.part data23_3 0 1530))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2387 1159 (by decide +kernel)) (Block.ok.part holds23_3 0 1530 (by decide +kernel)))

theorem holds22_3 : Block.ok 20 data22_3 :=
  Block.pass (b := (Block.part data23_2 47 2340)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 47 2340 (by decide +kernel))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 896 2651) (Block.part data23_2 0 47))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 896 2651 (by decide +kernel)) (Block.ok.part holds23_2 0 47 (by decide +kernel)))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2044 1502) (Block.part data23_1 0 896))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2044 1502 (by decide +kernel)) (Block.ok.part holds23_1 0 896 (by decide +kernel)))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2044)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2044 (by decide +kernel))

theorem holds21_10 : Block.ok 20 data21_10 :=
  Block.pass (b := (Block.part data22_6 1247 2659)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_6 1247 2659 (by decide +kernel))

theorem holds21_9 : Block.ok 20 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_5 2541 1364) (Block.part data22_6 0 1247))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2541 1364 (by decide +kernel)) (Block.ok.part holds22_6 0 1247 (by decide +kernel)))

theorem holds21_8 : Block.ok 20 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_4 3663 242) (Block.part data22_5 0 2541))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3663 242 (by decide +kernel)) (Block.ok.part holds22_5 0 2541 (by decide +kernel)))

theorem holds21_7 : Block.ok 20 data21_7 :=
  Block.pass (b := (Block.part data22_4 926 2737)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 926 2737 (by decide +kernel))

theorem holds21_6 : Block.ok 20 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_3 2286 1619) (Block.part data22_4 0 926))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2286 1619 (by decide +kernel)) (Block.ok.part holds22_4 0 926 (by decide +kernel)))

theorem holds21_5 : Block.ok 20 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_2 3634 271) (Block.part data22_3 0 2286))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3634 271 (by decide +kernel)) (Block.ok.part holds22_3 0 2286 (by decide +kernel)))

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.part data22_2 995 2639)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 995 2639 (by decide +kernel))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 2565 1340) (Block.part data22_2 0 995))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2565 1340 (by decide +kernel)) (Block.ok.part holds22_2 0 995 (by decide +kernel)))

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.part data22_1 424 2141)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 424 2141 (by decide +kernel))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 1988 1917) (Block.part data22_1 0 424))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 1988 1917 (by decide +kernel)) (Block.ok.part holds22_1 0 424 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 1988)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 1988 (by decide +kernel))

theorem holds20_15 : Block.ok 20 data20_15 :=
  Block.pass (b := (Block.part data21_10 997 2753)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_10 997 2753 (by decide +kernel))

theorem holds20_14 : Block.ok 20 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_9 2080 1670) (Block.part data21_10 0 997))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2080 1670 (by decide +kernel)) (Block.ok.part holds21_10 0 997 (by decide +kernel)))

theorem holds20_13 : Block.ok 20 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_8 3100 650) (Block.part data21_9 0 2080))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3100 650 (by decide +kernel)) (Block.ok.part holds21_9 0 2080 (by decide +kernel)))

theorem holds20_12 : Block.ok 20 data20_12 :=
  Block.pass (b := (Block.part data21_8 336 2764)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 336 2764 (by decide +kernel))

theorem holds20_11 : Block.ok 20 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_7 1320 2430) (Block.part data21_8 0 336))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1320 2430 (by decide +kernel)) (Block.ok.part holds21_8 0 336 (by decide +kernel)))

theorem holds20_10 : Block.ok 20 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_6 2524 1226) (Block.part data21_7 0 1320))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2524 1226 (by decide +kernel)) (Block.ok.part holds21_7 0 1320 (by decide +kernel)))

theorem holds20_9 : Block.ok 20 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_5 3592 158) (Block.part data21_6 0 2524))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3592 158 (by decide +kernel)) (Block.ok.part holds21_6 0 2524 (by decide +kernel)))

theorem holds20_8 : Block.ok 20 data20_8 :=
  Block.pass (b := (Block.part data21_5 853 2739)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 853 2739 (by decide +kernel))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_4 1882 1868) (Block.part data21_5 0 853))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1882 1868 (by decide +kernel)) (Block.ok.part holds21_5 0 853 (by decide +kernel)))

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_3 2732 1018) (Block.part data21_4 0 1882))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2732 1018 (by decide +kernel)) (Block.ok.part holds21_4 0 1882 (by decide +kernel)))

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.part data21_3 165 2567)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 165 2567 (by decide +kernel))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 1729 2021) (Block.part data21_3 0 165))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1729 2021 (by decide +kernel)) (Block.ok.part holds21_3 0 165 (by decide +kernel)))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_1 3221 529) (Block.part data21_2 0 1729))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3221 529 (by decide +kernel)) (Block.ok.part holds21_2 0 1729 (by decide +kernel)))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.part data21_1 761 2460)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 761 2460 (by decide +kernel))
