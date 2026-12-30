module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S057.Data

/-! Terminal root 16. The kernel checks every transition on 163,609 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S057
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds30_0 : Block.ok 16 data30_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := data30_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds30_0

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := data29_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds29_0

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.part data28_0 436 714)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 436 714 (by decide +kernel))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 436)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 436 (by decide +kernel))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.part data27_1 475 1638)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_1 475 1638 (by decide +kernel))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 943 1170) (Block.part data27_1 0 475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 943 1170 (by decide +kernel)) (Block.ok.part holds27_1 0 475 (by decide +kernel)))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 943)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 943 (by decide +kernel))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.part data26_2 384 2450)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_2 384 2450 (by decide +kernel))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_1 640 2193) (Block.part data26_2 0 384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 640 2193 (by decide +kernel)) (Block.ok.part holds26_2 0 384 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 1414 1419) (Block.part data26_1 0 640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 1414 1419 (by decide +kernel)) (Block.ok.part holds26_1 0 640 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1414)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1414 (by decide +kernel))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.part data25_3 897 2541)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_3 897 2541 (by decide +kernel))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_2 1922 1515) (Block.part data25_3 0 897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 1922 1515 (by decide +kernel)) (Block.ok.part holds25_3 0 897 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_1 2913 524) (Block.part data25_2 0 1922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2913 524 (by decide +kernel)) (Block.ok.part holds25_2 0 1922 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.part data25_1 324 2589)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_1 324 2589 (by decide +kernel))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 1651 1786) (Block.part data25_1 0 324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 1651 1786 (by decide +kernel)) (Block.ok.part holds25_1 0 324 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1651)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1651 (by decide +kernel))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.part data24_5 594 3006)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_5 594 3006 (by decide +kernel))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_4 1124 2475) (Block.part data24_5 0 594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1124 2475 (by decide +kernel)) (Block.ok.part holds24_5 0 594 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_3 1968 1631) (Block.part data24_4 0 1124))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 1968 1631 (by decide +kernel)) (Block.ok.part holds24_4 0 1124 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_2 2560 1040) (Block.part data24_3 0 1968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 2560 1040 (by decide +kernel)) (Block.ok.part holds24_3 0 1968 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_1 2966 633) (Block.part data24_2 0 2560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 2966 633 (by decide +kernel)) (Block.ok.part holds24_2 0 2560 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.part data24_1 251 2715)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 251 2715 (by decide +kernel))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 1489 2110) (Block.part data24_1 0 251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 1489 2110 (by decide +kernel)) (Block.ok.part holds24_1 0 251 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 1489)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 1489 (by decide +kernel))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.part data23_7 1235 2729)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_7 1235 2729 (by decide +kernel))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_6 2409 1554) (Block.part data23_7 0 1235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 2409 1554 (by decide +kernel)) (Block.ok.part holds23_7 0 1235 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_5 3211 753) (Block.part data23_6 0 2409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 3211 753 (by decide +kernel)) (Block.ok.part holds23_6 0 2409 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.part data23_5 97 3114)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_5 97 3114 (by decide +kernel))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_4 1037 2926) (Block.part data23_5 0 97))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1037 2926 (by decide +kernel)) (Block.ok.part holds23_5 0 97 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 1560 2404) (Block.part data23_4 0 1037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 1560 2404 (by decide +kernel)) (Block.ok.part holds23_4 0 1037 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 2123 1840) (Block.part data23_3 0 1560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2123 1840 (by decide +kernel)) (Block.ok.part holds23_3 0 1560 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_1 2999 965) (Block.part data23_2 0 2123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2999 965 (by decide +kernel)) (Block.ok.part holds23_2 0 2123 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.part data23_1 360 2639)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 360 2639 (by decide +kernel))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 1949 2014) (Block.part data23_1 0 360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 1949 2014 (by decide +kernel)) (Block.ok.part holds23_1 0 360 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 1949)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 1949 (by decide +kernel))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.part data22_10 1524 2348)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_10 1524 2348 (by decide +kernel))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_9 2757 1115) (Block.part data22_10 0 1524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 2757 1115 (by decide +kernel)) (Block.ok.part holds22_10 0 1524 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_8 3819 52) (Block.part data22_9 0 2757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 3819 52 (by decide +kernel)) (Block.ok.part holds22_9 0 2757 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.part data22_8 825 2994)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_8 825 2994 (by decide +kernel))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_7 1640 2232) (Block.part data22_8 0 825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 1640 2232 (by decide +kernel)) (Block.ok.part holds22_8 0 825 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_6 2328 1544) (Block.part data22_7 0 1640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 2328 1544 (by decide +kernel)) (Block.ok.part holds22_7 0 1640 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_5 3039 832) (Block.part data22_6 0 2328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 3039 832 (by decide +kernel)) (Block.ok.part holds22_6 0 2328 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_4 3560 312) (Block.part data22_5 0 3039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3560 312 (by decide +kernel)) (Block.ok.part holds22_5 0 3039 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.part data22_4 323 3237)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 323 3237 (by decide +kernel))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 1411 2461) (Block.part data22_4 0 323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1411 2461 (by decide +kernel)) (Block.ok.part holds22_4 0 323 (by decide +kernel)))
