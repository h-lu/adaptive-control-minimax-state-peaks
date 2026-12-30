module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S016.Data

/-! Terminal root 16. The kernel checks every transition on 160,658 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S016
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := data26_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds26_0

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := data25_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds25_0

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := data24_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds24_0

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := data23_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds23_0

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := data22_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds22_0

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.part data21_0 2160 896)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 2160 896 (by decide +kernel))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.part data21_0 1252 908)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 1252 908 (by decide +kernel))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 1252)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 1252 (by decide +kernel))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.part data20_2 1586 1521)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_2 1586 1521 (by decide +kernel))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.part data20_2 21 1565)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_2 21 1565 (by decide +kernel))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_1 1559 1548) (Block.part data20_2 0 21))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1559 1548 (by decide +kernel)) (Block.ok.part holds20_2 0 21 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_0 3073 33) (Block.part data20_1 0 1559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3073 33 (by decide +kernel)) (Block.ok.part holds20_1 0 1559 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.part data20_0 1489 1584)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 1489 1584 (by decide +kernel))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 1489)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 1489 (by decide +kernel))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.part data19_5 375 3059)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_5 375 3059 (by decide +kernel))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 1040 2394) (Block.part data19_5 0 375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1040 2394 (by decide +kernel)) (Block.ok.part holds19_5 0 375 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 1437 1997) (Block.part data19_4 0 1040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1437 1997 (by decide +kernel)) (Block.ok.part holds19_4 0 1040 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 1878 1556) (Block.part data19_3 0 1437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1878 1556 (by decide +kernel)) (Block.ok.part holds19_3 0 1437 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 2224 1210) (Block.part data19_2 0 1878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 2224 1210 (by decide +kernel)) (Block.ok.part holds19_2 0 1878 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2633 800) (Block.part data19_1 0 2224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2633 800 (by decide +kernel)) (Block.ok.part holds19_1 0 2224 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2633)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2633 (by decide +kernel))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 3563 322) data18_6)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 3563 322 (by decide +kernel)) holds18_6)

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 3682 203) (Block.part data18_5 0 3563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3682 203 (by decide +kernel)) (Block.ok.part holds18_5 0 3563 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 3519 367) (Block.part data18_4 0 3682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3519 367 (by decide +kernel)) (Block.ok.part holds18_4 0 3682 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 3431 454) (Block.part data18_3 0 3519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 3431 454 (by decide +kernel)) (Block.ok.part holds18_3 0 3519 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 3405 480) (Block.part data18_2 0 3431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 3405 480 (by decide +kernel)) (Block.ok.part holds18_2 0 3431 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3533 352) (Block.part data18_1 0 3405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3533 352 (by decide +kernel)) (Block.ok.part holds18_1 0 3405 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3533)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3533 (by decide +kernel))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.part data17_6 250 3782)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_6 250 3782 (by decide +kernel))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_5 911 3120) (Block.part data17_6 0 250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 911 3120 (by decide +kernel)) (Block.ok.part holds17_6 0 250 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_4 1252 2779) (Block.part data17_5 0 911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 1252 2779 (by decide +kernel)) (Block.ok.part holds17_5 0 911 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_3 1599 2433) (Block.part data17_4 0 1252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 1599 2433 (by decide +kernel)) (Block.ok.part holds17_4 0 1252 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_2 2004 2027) (Block.part data17_3 0 1599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2004 2027 (by decide +kernel)) (Block.ok.part holds17_3 0 1599 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 2460 1571) (Block.part data17_2 0 2004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 2460 1571 (by decide +kernel)) (Block.ok.part holds17_2 0 2004 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3192 839) (Block.part data17_1 0 2460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3192 839 (by decide +kernel)) (Block.ok.part holds17_1 0 2460 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3192)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3192 (by decide +kernel))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_6 2711 895) data16_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2711 895 (by decide +kernel)) holds16_7)

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 2063 1543) (Block.part data16_6 0 2711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 2063 1543 (by decide +kernel)) (Block.ok.part holds16_6 0 2711 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 1406 2199) (Block.part data16_5 0 2063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1406 2199 (by decide +kernel)) (Block.ok.part holds16_5 0 2063 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 870 2736) (Block.part data16_4 0 1406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 870 2736 (by decide +kernel)) (Block.ok.part holds16_4 0 1406 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 391 3215) (Block.part data16_3 0 870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 391 3215 (by decide +kernel)) (Block.ok.part holds16_3 0 870 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 151 3455) (Block.part data16_2 0 391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 151 3455 (by decide +kernel)) (Block.ok.part holds16_2 0 391 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 151 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_5 2998 824) data15_6)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 2998 824 (by decide +kernel)) holds15_6)

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 2264 1558) (Block.part data15_5 0 2998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 2264 1558 (by decide +kernel)) (Block.ok.part holds15_5 0 2998 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 1575 2247) (Block.part data15_4 0 2264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 1575 2247 (by decide +kernel)) (Block.ok.part holds15_4 0 2264 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 957 2865) (Block.part data15_3 0 1575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 957 2865 (by decide +kernel)) (Block.ok.part holds15_3 0 1575 (by decide +kernel)))
