module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S083.Data

/-! Terminal root 16. The kernel checks every transition on 160,299 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S083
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

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.part data26_0 927 1248)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 927 1248 (by decide +kernel))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 927)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 927 (by decide +kernel))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.part data25_1 649 1995)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_1 649 1995 (by decide +kernel))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 1535 1109) (Block.part data25_1 0 649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 1535 1109 (by decide +kernel)) (Block.ok.part holds25_1 0 649 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1535)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1535 (by decide +kernel))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.part data24_2 970 2162)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_2 970 2162 (by decide +kernel))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 1664 1467) (Block.part data24_2 0 970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 1664 1467 (by decide +kernel)) (Block.ok.part holds24_2 0 970 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2271 860) (Block.part data24_1 0 1664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2271 860 (by decide +kernel)) (Block.ok.part holds24_1 0 1664 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2271)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2271 (by decide +kernel))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.part data23_3 1701 2062)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_3 1701 2062 (by decide +kernel))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_2 3591 172) (Block.part data23_3 0 1701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3591 172 (by decide +kernel)) (Block.ok.part holds23_3 0 1701 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.part data23_2 1719 1872)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 1719 1872 (by decide +kernel))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_1 3595 168) (Block.part data23_2 0 1719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3595 168 (by decide +kernel)) (Block.ok.part holds23_2 0 1719 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.part data23_1 1710 1885)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 1710 1885 (by decide +kernel))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_0 3620 143) (Block.part data23_1 0 1710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3620 143 (by decide +kernel)) (Block.ok.part holds23_1 0 1710 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.part data23_0 1842 1778)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 1842 1778 (by decide +kernel))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 1842)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 1842 (by decide +kernel))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.part data22_7 2168 1562)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 2168 1562 (by decide +kernel))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.part data22_7 665 1503)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 665 1503 (by decide +kernel))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_6 3101 629) (Block.part data22_7 0 665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 3101 629 (by decide +kernel)) (Block.ok.part holds22_7 0 665 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.part data22_6 1739 1362)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_6 1739 1362 (by decide +kernel))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.part data22_6 252 1487)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_6 252 1487 (by decide +kernel))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_5 2541 1188) (Block.part data22_6 0 252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2541 1188 (by decide +kernel)) (Block.ok.part holds22_6 0 252 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.part data22_5 1076 1465)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_5 1076 1465 (by decide +kernel))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_4 3315 415) (Block.part data22_5 0 1076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3315 415 (by decide +kernel)) (Block.ok.part holds22_5 0 1076 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.part data22_4 1587 1728)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 1587 1728 (by decide +kernel))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_3 3518 212) (Block.part data22_4 0 1587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3518 212 (by decide +kernel)) (Block.ok.part holds22_4 0 1587 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.part data22_3 1641 1877)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 1641 1877 (by decide +kernel))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_2 3413 316) (Block.part data22_3 0 1641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3413 316 (by decide +kernel)) (Block.ok.part holds22_3 0 1641 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.part data22_2 1493 1920)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 1493 1920 (by decide +kernel))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 3055 675) (Block.part data22_2 0 1493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3055 675 (by decide +kernel)) (Block.ok.part holds22_2 0 1493 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 863 2192)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 863 2192 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2419 1310) (Block.part data22_1 0 863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2419 1310 (by decide +kernel)) (Block.ok.part holds22_1 0 863 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2419)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2419 (by decide +kernel))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.part data21_16 1762 2113)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_16 1762 2113 (by decide +kernel))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_15 3430 445) (Block.part data21_16 0 1762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 3430 445 (by decide +kernel)) (Block.ok.part holds21_16 0 1762 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.part data21_15 1303 2127)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_15 1303 2127 (by decide +kernel))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_14 3066 808) (Block.part data21_15 0 1303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 3066 808 (by decide +kernel)) (Block.ok.part holds21_15 0 1303 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.part data21_14 803 2263)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_14 803 2263 (by decide +kernel))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_13 2357 1518) (Block.part data21_14 0 803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2357 1518 (by decide +kernel)) (Block.ok.part holds21_14 0 803 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.part data21_13 25 2332)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_13 25 2332 (by decide +kernel))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_12 1646 2228) (Block.part data21_13 0 25))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 1646 2228 (by decide +kernel)) (Block.ok.part holds21_13 0 25 (by decide +kernel)))
