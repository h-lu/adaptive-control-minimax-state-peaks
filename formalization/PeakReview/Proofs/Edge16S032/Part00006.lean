module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S032.Data

/-! Terminal root 16. The kernel checks every transition on 161,801 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S032
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds31_0 : Block.ok 16 data31_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds30_0 : Block.ok 16 data30_0 :=
  Block.pass (b := data31_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds31_0

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := data30_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds30_0

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := data29_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds29_0

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := data28_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds28_0

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.part data27_0 1086 1063)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 1086 1063 (by decide +kernel))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1086)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1086 (by decide +kernel))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.part data26_1 1578 1742)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 1578 1742 (by decide +kernel))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_0 2934 386) (Block.part data26_1 0 1578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 2934 386 (by decide +kernel)) (Block.ok.part holds26_1 0 1578 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.part data26_0 1128 1806)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 1128 1806 (by decide +kernel))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1128)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1128 (by decide +kernel))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.part data25_3 861 2754)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_3 861 2754 (by decide +kernel))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_2 1792 1822) (Block.part data25_3 0 861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 1792 1822 (by decide +kernel)) (Block.ok.part holds25_3 0 861 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_1 2564 1050) (Block.part data25_2 0 1792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2564 1050 (by decide +kernel)) (Block.ok.part holds25_2 0 1792 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_0 3453 161) (Block.part data25_1 0 2564))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 3453 161 (by decide +kernel)) (Block.ok.part holds25_1 0 2564 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.part data25_0 1452 2001)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 1452 2001 (by decide +kernel))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1452)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1452 (by decide +kernel))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.part data24_5 946 2855)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_5 946 2855 (by decide +kernel))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_4 1710 2091) (Block.part data24_5 0 946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1710 2091 (by decide +kernel)) (Block.ok.part holds24_5 0 946 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 2346 1454) (Block.part data24_4 0 1710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 2346 1454 (by decide +kernel)) (Block.ok.part holds24_4 0 1710 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 2791 1010) (Block.part data24_3 0 2346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 2791 1010 (by decide +kernel)) (Block.ok.part holds24_3 0 2346 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 3207 594) (Block.part data24_2 0 2791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 3207 594 (by decide +kernel)) (Block.ok.part holds24_2 0 2791 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 3495 305) (Block.part data24_1 0 3207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3495 305 (by decide +kernel)) (Block.ok.part holds24_1 0 3207 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 3495)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 3495 (by decide +kernel))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.part data23_6 1442 2490)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_6 1442 2490 (by decide +kernel))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_5 2931 1001) (Block.part data23_6 0 1442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2931 1001 (by decide +kernel)) (Block.ok.part holds23_6 0 1442 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.part data23_5 520 2411)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_5 520 2411 (by decide +kernel))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_4 2120 1812) (Block.part data23_5 0 520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 2120 1812 (by decide +kernel)) (Block.ok.part holds23_5 0 520 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_3 3498 434) (Block.part data23_4 0 2120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 3498 434 (by decide +kernel)) (Block.ok.part holds23_4 0 2120 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.part data23_3 868 2630)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_3 868 2630 (by decide +kernel))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 2420 1512) (Block.part data23_3 0 868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2420 1512 (by decide +kernel)) (Block.ok.part holds23_3 0 868 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.part data23_2 4 2416)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 4 2416 (by decide +kernel))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 1181 2751) (Block.part data23_2 0 4))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1181 2751 (by decide +kernel)) (Block.ok.part holds23_2 0 4 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2476 1455) (Block.part data23_1 0 1181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2476 1455 (by decide +kernel)) (Block.ok.part holds23_1 0 1181 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2476)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2476 (by decide +kernel))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.part data22_10 1253 2496)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_10 1253 2496 (by decide +kernel))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_9 2455 1294) (Block.part data22_10 0 1253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 2455 1294 (by decide +kernel)) (Block.ok.part holds22_10 0 1253 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_8 3489 259) (Block.part data22_9 0 2455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 3489 259 (by decide +kernel)) (Block.ok.part holds22_9 0 2455 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.part data22_8 765 2724)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_8 765 2724 (by decide +kernel))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_7 2004 1745) (Block.part data22_8 0 765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2004 1745 (by decide +kernel)) (Block.ok.part holds22_8 0 765 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_6 3086 663) (Block.part data22_7 0 2004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 3086 663 (by decide +kernel)) (Block.ok.part holds22_7 0 2004 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.part data22_6 264 2822)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_6 264 2822 (by decide +kernel))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_5 1184 2564) (Block.part data22_6 0 264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1184 2564 (by decide +kernel)) (Block.ok.part holds22_6 0 264 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_4 2398 1351) (Block.part data22_5 0 1184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2398 1351 (by decide +kernel)) (Block.ok.part holds22_5 0 1184 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.part data22_4 86 2312)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 86 2312 (by decide +kernel))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 1429 2320) (Block.part data22_4 0 86))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1429 2320 (by decide +kernel)) (Block.ok.part holds22_4 0 86 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 2622 1126) (Block.part data22_3 0 1429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2622 1126 (by decide +kernel)) (Block.ok.part holds22_3 0 1429 (by decide +kernel)))
