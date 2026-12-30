module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S081S000.Data

/-! Terminal root 16. The kernel checks every transition on 118,108 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 958 1205)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 958 1205 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 958)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 958 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_1 501 1548)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 501 1548 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 1360 689) (Block.part data4_1 0 501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 1360 689 (by decide +kernel)) (Block.ok.part holds4_1 0 501 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1360)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1360 (by decide +kernel))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_2 633 2218)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 633 2218 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 1612 1239) (Block.part data3_2 0 633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1612 1239 (by decide +kernel)) (Block.ok.part holds3_2 0 633 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_1 165 1447)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 165 1447 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 1383 1467) (Block.part data3_1 0 165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 1383 1467 (by decide +kernel)) (Block.ok.part holds3_1 0 165 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1383)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1383 (by decide +kernel))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.part data2_4 1109 2705)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_4 1109 2705 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_3 2378 1436) (Block.part data2_4 0 1109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2378 1436 (by decide +kernel)) (Block.ok.part holds2_4 0 1109 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_2 3661 153) (Block.part data2_3 0 2378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 3661 153 (by decide +kernel)) (Block.ok.part holds2_3 0 2378 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_2 1383 2278)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 1383 2278 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_1 3188 626) (Block.part data2_2 0 1383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3188 626 (by decide +kernel)) (Block.ok.part holds2_2 0 1383 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_1 1379 1809)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 1379 1809 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_0 3353 461) (Block.part data2_1 0 1379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3353 461 (by decide +kernel)) (Block.ok.part holds2_1 0 1379 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 1405 1948)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1405 1948 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1405)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1405 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_8 815 3002)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_8 815 3002 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_7 1531 2285) (Block.part data1_8 0 815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1531 2285 (by decide +kernel)) (Block.ok.part holds1_8 0 815 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_6 2494 1322) (Block.part data1_7 0 1531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2494 1322 (by decide +kernel)) (Block.ok.part holds1_7 0 1531 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_5 3313 503) (Block.part data1_6 0 2494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3313 503 (by decide +kernel)) (Block.ok.part holds1_6 0 2494 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.part data1_5 387 2926)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 387 2926 (by decide +kernel))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_4 1372 2444) (Block.part data1_5 0 387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1372 2444 (by decide +kernel)) (Block.ok.part holds1_5 0 387 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_3 2425 1391) (Block.part data1_4 0 1372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2425 1391 (by decide +kernel)) (Block.ok.part holds1_4 0 1372 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_2 3595 221) (Block.part data1_3 0 2425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3595 221 (by decide +kernel)) (Block.ok.part holds1_3 0 2425 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.part data1_2 1232 2363)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 1232 2363 (by decide +kernel))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_1 2761 1055) (Block.part data1_2 0 1232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2761 1055 (by decide +kernel)) (Block.ok.part holds1_2 0 1232 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.part data1_1 330 2431)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 330 2431 (by decide +kernel))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 1879 1937) (Block.part data1_1 0 330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 1879 1937 (by decide +kernel)) (Block.ok.part holds1_1 0 330 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 1879)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 1879 (by decide +kernel))
