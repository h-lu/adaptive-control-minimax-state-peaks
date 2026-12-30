module

public import PeakReview.Proofs.Edge16S101S009.Part00020

/-! Terminal root 16. The kernel checks every transition on 166,087 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_15 1721 2246) (Block.part data7_16 0 1920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 1721 2246 (by decide +kernel)) (Block.ok.part holds7_16 0 1920 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_14 1556 2412) (Block.part data7_15 0 1721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 1556 2412 (by decide +kernel)) (Block.ok.part holds7_15 0 1721 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_13 1273 2694) (Block.part data7_14 0 1556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 1273 2694 (by decide +kernel)) (Block.ok.part holds7_14 0 1556 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_12 912 3056) (Block.part data7_13 0 1273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 912 3056 (by decide +kernel)) (Block.ok.part holds7_13 0 1273 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_11 601 3366) (Block.part data7_12 0 912))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 601 3366 (by decide +kernel)) (Block.ok.part holds7_12 0 912 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_10 282 3685) (Block.part data7_11 0 601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 282 3685 (by decide +kernel)) (Block.ok.part holds7_11 0 601 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_8 3943 24) (Block.add data7_9 (Block.part data7_10 0 282)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 3943 24 (by decide +kernel)) (Block.ok.add holds7_9 (Block.ok.part holds7_10 0 282 (by decide +kernel))))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_7 3803 165) (Block.part data7_8 0 3943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3803 165 (by decide +kernel)) (Block.ok.part holds7_8 0 3943 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_6 3566 401) (Block.part data7_7 0 3803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 3566 401 (by decide +kernel)) (Block.ok.part holds7_7 0 3803 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_5 3303 664) (Block.part data7_6 0 3566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3303 664 (by decide +kernel)) (Block.ok.part holds7_6 0 3566 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 2845 1123) (Block.part data7_5 0 3303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2845 1123 (by decide +kernel)) (Block.ok.part holds7_5 0 3303 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 2279 1688) (Block.part data7_4 0 2845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 2279 1688 (by decide +kernel)) (Block.ok.part holds7_4 0 2845 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 1512 2456) (Block.part data7_3 0 2279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1512 2456 (by decide +kernel)) (Block.ok.part holds7_3 0 2279 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 809 3158) (Block.part data7_2 0 1512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 809 3158 (by decide +kernel)) (Block.ok.part holds7_2 0 1512 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 809 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_21 3686 292) data6_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 3686 292 (by decide +kernel)) holds6_22)

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_20 3273 705) (Block.part data6_21 0 3686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 3273 705 (by decide +kernel)) (Block.ok.part holds6_21 0 3686 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_19 2827 1151) (Block.part data6_20 0 3273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 2827 1151 (by decide +kernel)) (Block.ok.part holds6_20 0 3273 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_18 2086 1892) (Block.part data6_19 0 2827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 2086 1892 (by decide +kernel)) (Block.ok.part holds6_19 0 2827 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_17 1476 2502) (Block.part data6_18 0 2086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 1476 2502 (by decide +kernel)) (Block.ok.part holds6_18 0 2086 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_16 883 3095) (Block.part data6_17 0 1476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 883 3095 (by decide +kernel)) (Block.ok.part holds6_17 0 1476 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_15 380 3598) (Block.part data6_16 0 883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 380 3598 (by decide +kernel)) (Block.ok.part holds6_16 0 883 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_13 3964 14) (Block.add data6_14 (Block.part data6_15 0 380)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 3964 14 (by decide +kernel)) (Block.ok.add holds6_14 (Block.ok.part holds6_15 0 380 (by decide +kernel))))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_12 3584 394) (Block.part data6_13 0 3964))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 3584 394 (by decide +kernel)) (Block.ok.part holds6_13 0 3964 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_11 3146 833) (Block.part data6_12 0 3584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 3146 833 (by decide +kernel)) (Block.ok.part holds6_12 0 3584 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_10 2559 1419) (Block.part data6_11 0 3146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 2559 1419 (by decide +kernel)) (Block.ok.part holds6_11 0 3146 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_9 1841 2137) (Block.part data6_10 0 2559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 1841 2137 (by decide +kernel)) (Block.ok.part holds6_10 0 2559 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_8 1173 2805) (Block.part data6_9 0 1841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 1173 2805 (by decide +kernel)) (Block.ok.part holds6_9 0 1841 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_7 547 3431) (Block.part data6_8 0 1173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 547 3431 (by decide +kernel)) (Block.ok.part holds6_8 0 1173 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_6 57 3921) (Block.part data6_7 0 547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 57 3921 (by decide +kernel)) (Block.ok.part holds6_7 0 547 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 3439 539) (Block.add data6_5 (Block.part data6_6 0 57)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3439 539 (by decide +kernel)) (Block.ok.add holds6_5 (Block.ok.part holds6_6 0 57 (by decide +kernel))))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 2733 1245) (Block.part data6_4 0 3439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2733 1245 (by decide +kernel)) (Block.ok.part holds6_4 0 3439 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 1917 2061) (Block.part data6_3 0 2733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1917 2061 (by decide +kernel)) (Block.ok.part holds6_3 0 2733 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 993 2985) (Block.part data6_2 0 1917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 993 2985 (by decide +kernel)) (Block.ok.part holds6_2 0 1917 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 993 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_18 3454 473) data5_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 3454 473 (by decide +kernel)) holds5_19)

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_17 2967 960) (Block.part data5_18 0 3454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 2967 960 (by decide +kernel)) (Block.ok.part holds5_18 0 3454 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_16 2387 1540) (Block.part data5_17 0 2967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 2387 1540 (by decide +kernel)) (Block.ok.part holds5_17 0 2967 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_15 1783 2144) (Block.part data5_16 0 2387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 1783 2144 (by decide +kernel)) (Block.ok.part holds5_16 0 2387 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_14 1004 2924) (Block.part data5_15 0 1783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 1004 2924 (by decide +kernel)) (Block.ok.part holds5_15 0 1783 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_13 365 3562) (Block.part data5_14 0 1004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 365 3562 (by decide +kernel)) (Block.ok.part holds5_14 0 1004 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_11 3783 144) (Block.add data5_12 (Block.part data5_13 0 365)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 3783 144 (by decide +kernel)) (Block.ok.add holds5_12 (Block.ok.part holds5_13 0 365 (by decide +kernel))))
