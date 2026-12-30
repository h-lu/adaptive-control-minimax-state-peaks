module

public import PeakReview.Proofs.Edge20S002.Part00020

/-! Terminal root 20. The kernel checks every transition on 168,801 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_3 3182 846) (Block.part data18_4 0 2437))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3182 846 (by decide +kernel)) (Block.ok.part holds18_4 0 2437 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_2 3978 50) (Block.part data18_3 0 3182))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 3978 50 (by decide +kernel)) (Block.ok.part holds18_3 0 3182 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.part data18_2 748 3230)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_2 748 3230 (by decide +kernel))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 1719 2309) (Block.part data18_2 0 748))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1719 2309 (by decide +kernel)) (Block.ok.part holds18_2 0 748 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 2759 1269) (Block.part data18_1 0 1719))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 2759 1269 (by decide +kernel)) (Block.ok.part holds18_1 0 1719 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 2759)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 2759 (by decide +kernel))

theorem holds16_33 : Block.ok 20 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_31 3925 79) data17_32)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 3925 79 (by decide +kernel)) holds17_32)

theorem holds16_32 : Block.ok 20 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_30 3901 103) (Block.part data17_31 0 3925))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 3901 103 (by decide +kernel)) (Block.ok.part holds17_31 0 3925 (by decide +kernel)))

theorem holds16_31 : Block.ok 20 data16_31 :=
  Block.pass (b := (Block.part data17_30 2 3899)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_30 2 3899 (by decide +kernel))

theorem holds16_30 : Block.ok 20 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_29 179 3825) (Block.part data17_30 0 2))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 179 3825 (by decide +kernel)) (Block.ok.part holds17_30 0 2 (by decide +kernel)))

theorem holds16_29 : Block.ok 20 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_28 344 3660) (Block.part data17_29 0 179))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 344 3660 (by decide +kernel)) (Block.ok.part holds17_29 0 179 (by decide +kernel)))

theorem holds16_28 : Block.ok 20 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_27 430 3574) (Block.part data17_28 0 344))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 430 3574 (by decide +kernel)) (Block.ok.part holds17_28 0 344 (by decide +kernel)))

theorem holds16_27 : Block.ok 20 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_26 517 3487) (Block.part data17_27 0 430))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 517 3487 (by decide +kernel)) (Block.ok.part holds17_27 0 430 (by decide +kernel)))

theorem holds16_26 : Block.ok 20 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_25 488 3516) (Block.part data17_26 0 517))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 488 3516 (by decide +kernel)) (Block.ok.part holds17_26 0 517 (by decide +kernel)))

theorem holds16_25 : Block.ok 20 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_24 555 3449) (Block.part data17_25 0 488))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 555 3449 (by decide +kernel)) (Block.ok.part holds17_25 0 488 (by decide +kernel)))

theorem holds16_24 : Block.ok 20 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_23 601 3403) (Block.part data17_24 0 555))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 601 3403 (by decide +kernel)) (Block.ok.part holds17_24 0 555 (by decide +kernel)))

theorem holds16_23 : Block.ok 20 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_22 670 3333) (Block.part data17_23 0 601))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 670 3333 (by decide +kernel)) (Block.ok.part holds17_23 0 601 (by decide +kernel)))

theorem holds16_22 : Block.ok 20 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_21 765 3239) (Block.part data17_22 0 670))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 765 3239 (by decide +kernel)) (Block.ok.part holds17_22 0 670 (by decide +kernel)))

theorem holds16_21 : Block.ok 20 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_20 861 3143) (Block.part data17_21 0 765))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 861 3143 (by decide +kernel)) (Block.ok.part holds17_21 0 765 (by decide +kernel)))

theorem holds16_20 : Block.ok 20 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_19 1112 2892) (Block.part data17_20 0 861))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 1112 2892 (by decide +kernel)) (Block.ok.part holds17_20 0 861 (by decide +kernel)))

theorem holds16_19 : Block.ok 20 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_18 1273 2731) (Block.part data17_19 0 1112))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 1273 2731 (by decide +kernel)) (Block.ok.part holds17_19 0 1112 (by decide +kernel)))

theorem holds16_18 : Block.ok 20 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_17 1491 2513) (Block.part data17_18 0 1273))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 1491 2513 (by decide +kernel)) (Block.ok.part holds17_18 0 1273 (by decide +kernel)))

theorem holds16_17 : Block.ok 20 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_16 1705 2299) (Block.part data17_17 0 1491))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 1705 2299 (by decide +kernel)) (Block.ok.part holds17_17 0 1491 (by decide +kernel)))

theorem holds16_16 : Block.ok 20 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_15 1738 2266) (Block.part data17_16 0 1705))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 1738 2266 (by decide +kernel)) (Block.ok.part holds17_16 0 1705 (by decide +kernel)))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_14 1582 2422) (Block.part data17_15 0 1738))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 1582 2422 (by decide +kernel)) (Block.ok.part holds17_15 0 1738 (by decide +kernel)))

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_13 1412 2592) (Block.part data17_14 0 1582))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 1412 2592 (by decide +kernel)) (Block.ok.part holds17_14 0 1582 (by decide +kernel)))

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_12 1298 2706) (Block.part data17_13 0 1412))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 1298 2706 (by decide +kernel)) (Block.ok.part holds17_13 0 1412 (by decide +kernel)))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_11 1376 2627) (Block.part data17_12 0 1298))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 1376 2627 (by decide +kernel)) (Block.ok.part holds17_12 0 1298 (by decide +kernel)))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_10 1434 2570) (Block.part data17_11 0 1376))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1434 2570 (by decide +kernel)) (Block.ok.part holds17_11 0 1376 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_9 1488 2516) (Block.part data17_10 0 1434))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 1488 2516 (by decide +kernel)) (Block.ok.part holds17_10 0 1434 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_8 1640 2364) (Block.part data17_9 0 1488))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 1640 2364 (by decide +kernel)) (Block.ok.part holds17_9 0 1488 (by decide +kernel)))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_7 1825 2179) (Block.part data17_8 0 1640))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1825 2179 (by decide +kernel)) (Block.ok.part holds17_8 0 1640 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_6 1912 2092) (Block.part data17_7 0 1825))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1912 2092 (by decide +kernel)) (Block.ok.part holds17_7 0 1825 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_5 2072 1932) (Block.part data17_6 0 1912))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 2072 1932 (by decide +kernel)) (Block.ok.part holds17_6 0 1912 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_4 2287 1717) (Block.part data17_5 0 2072))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 2287 1717 (by decide +kernel)) (Block.ok.part holds17_5 0 2072 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_3 2475 1529) (Block.part data17_4 0 2287))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 2475 1529 (by decide +kernel)) (Block.ok.part holds17_4 0 2287 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_2 2715 1289) (Block.part data17_3 0 2475))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2715 1289 (by decide +kernel)) (Block.ok.part holds17_3 0 2475 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 3033 971) (Block.part data17_2 0 2715))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 3033 971 (by decide +kernel)) (Block.ok.part holds17_2 0 2715 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3341 662) (Block.part data17_1 0 3033))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3341 662 (by decide +kernel)) (Block.ok.part holds17_1 0 3033 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3341)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3341 (by decide +kernel))

theorem holds15_31 : Block.ok 20 data15_31 :=
  Block.pass (b := (Block.add (Block.part data16_32 3417 606) data16_33)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_32 3417 606 (by decide +kernel)) holds16_33)

theorem holds15_30 : Block.ok 20 data15_30 :=
  Block.pass (b := (Block.add (Block.part data16_31 2852 1171) (Block.part data16_32 0 3417))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_31 2852 1171 (by decide +kernel)) (Block.ok.part holds16_32 0 3417 (by decide +kernel)))
