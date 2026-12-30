module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S015.Data

/-! Terminal root 20. The kernel checks every transition on 162,319 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S015
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds31_0 : Block.ok 20 data31_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds30_0 : Block.ok 20 data30_0 :=
  Block.pass (b := data31_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds31_0

theorem holds29_0 : Block.ok 20 data29_0 :=
  Block.pass (b := data30_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds30_0

theorem holds28_0 : Block.ok 20 data28_0 :=
  Block.pass (b := data29_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds29_0

theorem holds27_0 : Block.ok 20 data27_0 :=
  Block.pass (b := data28_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds28_0

theorem holds26_1 : Block.ok 20 data26_1 :=
  Block.pass (b := (Block.part data27_0 1216 1638)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 1216 1638 (by decide +kernel))

theorem holds26_0 : Block.ok 20 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1216)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1216 (by decide +kernel))

theorem holds25_3 : Block.ok 20 data25_3 :=
  Block.pass (b := (Block.part data26_1 2289 1211)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 2289 1211 (by decide +kernel))

theorem holds25_2 : Block.ok 20 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_0 3406 93) (Block.part data26_1 0 2289))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 3406 93 (by decide +kernel)) (Block.ok.part holds26_1 0 2289 (by decide +kernel)))

theorem holds25_1 : Block.ok 20 data25_1 :=
  Block.pass (b := (Block.part data26_0 1557 1849)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 1557 1849 (by decide +kernel))

theorem holds25_0 : Block.ok 20 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1557)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1557 (by decide +kernel))

theorem holds24_5 : Block.ok 20 data24_5 :=
  Block.pass (b := (Block.part data25_3 1391 2079)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_3 1391 2079 (by decide +kernel))

theorem holds24_4 : Block.ok 20 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_2 3314 155) (Block.part data25_3 0 1391))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 3314 155 (by decide +kernel)) (Block.ok.part holds25_3 0 1391 (by decide +kernel)))

theorem holds24_3 : Block.ok 20 data24_3 :=
  Block.pass (b := (Block.part data25_2 729 2585)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_2 729 2585 (by decide +kernel))

theorem holds24_2 : Block.ok 20 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 1618 1851) (Block.part data25_2 0 729))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 1618 1851 (by decide +kernel)) (Block.ok.part holds25_2 0 729 (by decide +kernel)))

theorem holds24_1 : Block.ok 20 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 2775 694) (Block.part data25_1 0 1618))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2775 694 (by decide +kernel)) (Block.ok.part holds25_1 0 1618 (by decide +kernel)))

theorem holds24_0 : Block.ok 20 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 2775)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 2775 (by decide +kernel))

theorem holds23_8 : Block.ok 20 data23_8 :=
  Block.pass (b := (Block.part data24_5 1168 2658)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_5 1168 2658 (by decide +kernel))

theorem holds23_7 : Block.ok 20 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_4 2502 1324) (Block.part data24_5 0 1168))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 2502 1324 (by decide +kernel)) (Block.ok.part holds24_5 0 1168 (by decide +kernel)))

theorem holds23_6 : Block.ok 20 data23_6 :=
  Block.pass (b := (Block.part data24_4 476 2026)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_4 476 2026 (by decide +kernel))

theorem holds23_5 : Block.ok 20 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_3 1721 2104) (Block.part data24_4 0 476))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 1721 2104 (by decide +kernel)) (Block.ok.part holds24_4 0 476 (by decide +kernel)))

theorem holds23_4 : Block.ok 20 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_2 2591 1235) (Block.part data24_3 0 1721))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 2591 1235 (by decide +kernel)) (Block.ok.part holds24_3 0 1721 (by decide +kernel)))

theorem holds23_3 : Block.ok 20 data23_3 :=
  Block.pass (b := (Block.part data24_2 63 2528)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_2 63 2528 (by decide +kernel))

theorem holds23_2 : Block.ok 20 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 1405 2421) (Block.part data24_2 0 63))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 1405 2421 (by decide +kernel)) (Block.ok.part holds24_2 0 63 (by decide +kernel)))

theorem holds23_1 : Block.ok 20 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 3034 791) (Block.part data24_1 0 1405))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3034 791 (by decide +kernel)) (Block.ok.part holds24_1 0 1405 (by decide +kernel)))

theorem holds23_0 : Block.ok 20 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 3034)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 3034 (by decide +kernel))

theorem holds22_11 : Block.ok 20 data22_11 :=
  Block.pass (b := (Block.part data23_8 464 3171)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_8 464 3171 (by decide +kernel))

theorem holds22_10 : Block.ok 20 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_7 1136 2499) (Block.part data23_8 0 464))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 1136 2499 (by decide +kernel)) (Block.ok.part holds23_8 0 464 (by decide +kernel)))

theorem holds22_9 : Block.ok 20 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_6 2191 1443) (Block.part data23_7 0 1136))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 2191 1443 (by decide +kernel)) (Block.ok.part holds23_7 0 1136 (by decide +kernel)))

theorem holds22_8 : Block.ok 20 data22_8 :=
  Block.pass (b := (Block.part data23_6 72 2119)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_6 72 2119 (by decide +kernel))

theorem holds22_7 : Block.ok 20 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_5 1208 2427) (Block.part data23_6 0 72))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 1208 2427 (by decide +kernel)) (Block.ok.part holds23_6 0 72 (by decide +kernel)))

theorem holds22_6 : Block.ok 20 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_4 1734 1901) (Block.part data23_5 0 1208))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1734 1901 (by decide +kernel)) (Block.ok.part holds23_5 0 1208 (by decide +kernel)))

theorem holds22_5 : Block.ok 20 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 2502 1132) (Block.part data23_4 0 1734))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2502 1132 (by decide +kernel)) (Block.ok.part holds23_4 0 1734 (by decide +kernel)))

theorem holds22_4 : Block.ok 20 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 3442 193) (Block.part data23_3 0 2502))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3442 193 (by decide +kernel)) (Block.ok.part holds23_3 0 2502 (by decide +kernel)))

theorem holds22_3 : Block.ok 20 data22_3 :=
  Block.pass (b := (Block.part data23_2 409 3033)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 409 3033 (by decide +kernel))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 1621 2014) (Block.part data23_2 0 409))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1621 2014 (by decide +kernel)) (Block.ok.part holds23_2 0 409 (by decide +kernel)))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2512 1122) (Block.part data23_1 0 1621))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2512 1122 (by decide +kernel)) (Block.ok.part holds23_1 0 1621 (by decide +kernel)))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2512)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2512 (by decide +kernel))

theorem holds21_17 : Block.ok 20 data21_17 :=
  Block.pass (b := (Block.part data22_11 1253 2695)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_11 1253 2695 (by decide +kernel))

theorem holds21_16 : Block.ok 20 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_10 2393 1554) (Block.part data22_11 0 1253))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 2393 1554 (by decide +kernel)) (Block.ok.part holds22_11 0 1253 (by decide +kernel)))

theorem holds21_15 : Block.ok 20 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_9 3466 481) (Block.part data22_10 0 2393))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 3466 481 (by decide +kernel)) (Block.ok.part holds22_10 0 2393 (by decide +kernel)))

theorem holds21_14 : Block.ok 20 data21_14 :=
  Block.pass (b := (Block.part data22_9 959 2507)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_9 959 2507 (by decide +kernel))

theorem holds21_13 : Block.ok 20 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_8 2550 1398) (Block.part data22_9 0 959))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 2550 1398 (by decide +kernel)) (Block.ok.part holds22_9 0 959 (by decide +kernel)))

theorem holds21_12 : Block.ok 20 data21_12 :=
  Block.pass (b := (Block.part data22_8 247 2303)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_8 247 2303 (by decide +kernel))

theorem holds21_11 : Block.ok 20 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_7 2001 1946) (Block.part data22_8 0 247))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2001 1946 (by decide +kernel)) (Block.ok.part holds22_8 0 247 (by decide +kernel)))

theorem holds21_10 : Block.ok 20 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_6 3535 412) (Block.part data22_7 0 2001))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 3535 412 (by decide +kernel)) (Block.ok.part holds22_7 0 2001 (by decide +kernel)))

theorem holds21_9 : Block.ok 20 data21_9 :=
  Block.pass (b := (Block.part data22_6 625 2910)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_6 625 2910 (by decide +kernel))
