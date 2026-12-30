module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S003.Data

/-! Terminal root 20. The kernel checks every transition on 160,236 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds29_0 : Block.ok 20 data29_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds28_0 : Block.ok 20 data28_0 :=
  Block.pass (b := data29_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds29_0

theorem holds27_0 : Block.ok 20 data27_0 :=
  Block.pass (b := data28_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds28_0

theorem holds26_1 : Block.ok 20 data26_1 :=
  Block.pass (b := (Block.part data27_0 531 807)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 531 807 (by decide +kernel))

theorem holds26_0 : Block.ok 20 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 531)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 531 (by decide +kernel))

theorem holds25_3 : Block.ok 20 data25_3 :=
  Block.pass (b := (Block.part data26_1 1513 627)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 1513 627 (by decide +kernel))

theorem holds25_2 : Block.ok 20 data25_2 :=
  Block.pass (b := (Block.part data26_1 332 1181)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 332 1181 (by decide +kernel))

theorem holds25_1 : Block.ok 20 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 880 1259) (Block.part data26_1 0 332))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 880 1259 (by decide +kernel)) (Block.ok.part holds26_1 0 332 (by decide +kernel)))

theorem holds25_0 : Block.ok 20 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 880)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 880 (by decide +kernel))

theorem holds24_6 : Block.ok 20 data24_6 :=
  Block.pass (b := (Block.part data25_3 1764 1350)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_3 1764 1350 (by decide +kernel))

theorem holds24_5 : Block.ok 20 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_2 3052 61) (Block.part data25_3 0 1764))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 3052 61 (by decide +kernel)) (Block.ok.part holds25_3 0 1764 (by decide +kernel)))

theorem holds24_4 : Block.ok 20 data24_4 :=
  Block.pass (b := (Block.part data25_2 1094 1958)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_2 1094 1958 (by decide +kernel))

theorem holds24_3 : Block.ok 20 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_1 2312 801) (Block.part data25_2 0 1094))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2312 801 (by decide +kernel)) (Block.ok.part holds25_2 0 1094 (by decide +kernel)))

theorem holds24_2 : Block.ok 20 data24_2 :=
  Block.pass (b := (Block.part data25_1 365 1947)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_1 365 1947 (by decide +kernel))

theorem holds24_1 : Block.ok 20 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 1716 1397) (Block.part data25_1 0 365))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 1716 1397 (by decide +kernel)) (Block.ok.part holds25_1 0 365 (by decide +kernel)))

theorem holds24_0 : Block.ok 20 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1716)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1716 (by decide +kernel))

theorem holds23_9 : Block.ok 20 data23_9 :=
  Block.pass (b := (Block.part data24_6 996 2728)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_6 996 2728 (by decide +kernel))

theorem holds23_8 : Block.ok 20 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_5 1780 1943) (Block.part data24_6 0 996))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1780 1943 (by decide +kernel)) (Block.ok.part holds24_6 0 996 (by decide +kernel)))

theorem holds23_7 : Block.ok 20 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_4 2654 1069) (Block.part data24_5 0 1780))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 2654 1069 (by decide +kernel)) (Block.ok.part holds24_5 0 1780 (by decide +kernel)))

theorem holds23_6 : Block.ok 20 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_3 3583 140) (Block.part data24_4 0 2654))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 3583 140 (by decide +kernel)) (Block.ok.part holds24_4 0 2654 (by decide +kernel)))

theorem holds23_5 : Block.ok 20 data23_5 :=
  Block.pass (b := (Block.part data24_3 724 2859)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_3 724 2859 (by decide +kernel))

theorem holds23_4 : Block.ok 20 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_2 2408 1315) (Block.part data24_3 0 724))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 2408 1315 (by decide +kernel)) (Block.ok.part holds24_3 0 724 (by decide +kernel)))

theorem holds23_3 : Block.ok 20 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_1 3647 76) (Block.part data24_2 0 2408))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 3647 76 (by decide +kernel)) (Block.ok.part holds24_2 0 2408 (by decide +kernel)))

theorem holds23_2 : Block.ok 20 data23_2 :=
  Block.pass (b := (Block.part data24_1 1226 2421)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 1226 2421 (by decide +kernel))

theorem holds23_1 : Block.ok 20 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2312 1411) (Block.part data24_1 0 1226))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2312 1411 (by decide +kernel)) (Block.ok.part holds24_1 0 1226 (by decide +kernel)))

theorem holds23_0 : Block.ok 20 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2312)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2312 (by decide +kernel))

theorem holds22_13 : Block.ok 20 data22_13 :=
  Block.pass (b := (Block.part data23_9 914 3017)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_9 914 3017 (by decide +kernel))

theorem holds22_12 : Block.ok 20 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_8 1722 2208) (Block.part data23_9 0 914))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 1722 2208 (by decide +kernel)) (Block.ok.part holds23_9 0 914 (by decide +kernel)))

theorem holds22_11 : Block.ok 20 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_7 2362 1568) (Block.part data23_8 0 1722))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 2362 1568 (by decide +kernel)) (Block.ok.part holds23_8 0 1722 (by decide +kernel)))

theorem holds22_10 : Block.ok 20 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_6 2841 1090) (Block.part data23_7 0 2362))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 2841 1090 (by decide +kernel)) (Block.ok.part holds23_7 0 2362 (by decide +kernel)))

theorem holds22_9 : Block.ok 20 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_5 3639 291) (Block.part data23_6 0 2841))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 3639 291 (by decide +kernel)) (Block.ok.part holds23_6 0 2841 (by decide +kernel)))

theorem holds22_8 : Block.ok 20 data22_8 :=
  Block.pass (b := (Block.part data23_5 679 2960)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_5 679 2960 (by decide +kernel))

theorem holds22_7 : Block.ok 20 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_4 2213 1717) (Block.part data23_5 0 679))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 2213 1717 (by decide +kernel)) (Block.ok.part holds23_5 0 679 (by decide +kernel)))

theorem holds22_6 : Block.ok 20 data22_6 :=
  Block.pass (b := (Block.part data23_4 148 2065)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_4 148 2065 (by decide +kernel))

theorem holds22_5 : Block.ok 20 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 1453 2478) (Block.part data23_4 0 148))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 1453 2478 (by decide +kernel)) (Block.ok.part holds23_4 0 148 (by decide +kernel)))

theorem holds22_4 : Block.ok 20 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 2701 1229) (Block.part data23_3 0 1453))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2701 1229 (by decide +kernel)) (Block.ok.part holds23_3 0 1453 (by decide +kernel)))

theorem holds22_3 : Block.ok 20 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_1 3880 50) (Block.part data23_2 0 2701))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3880 50 (by decide +kernel)) (Block.ok.part holds23_2 0 2701 (by decide +kernel)))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.part data23_1 1034 2846)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 1034 2846 (by decide +kernel))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2124 1806) (Block.part data23_1 0 1034))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2124 1806 (by decide +kernel)) (Block.ok.part holds23_1 0 1034 (by decide +kernel)))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2124)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2124 (by decide +kernel))

theorem holds21_16 : Block.ok 20 data21_16 :=
  Block.pass (b := (Block.part data22_13 280 3481)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_13 280 3481 (by decide +kernel))

theorem holds21_15 : Block.ok 20 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_12 872 2888) (Block.part data22_13 0 280))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 872 2888 (by decide +kernel)) (Block.ok.part holds22_13 0 280 (by decide +kernel)))

theorem holds21_14 : Block.ok 20 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_11 1041 2719) (Block.part data22_12 0 872))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 1041 2719 (by decide +kernel)) (Block.ok.part holds22_12 0 872 (by decide +kernel)))

theorem holds21_13 : Block.ok 20 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_10 1351 2409) (Block.part data22_11 0 1041))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 1351 2409 (by decide +kernel)) (Block.ok.part holds22_11 0 1041 (by decide +kernel)))

theorem holds21_12 : Block.ok 20 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_9 1480 2280) (Block.part data22_10 0 1351))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1480 2280 (by decide +kernel)) (Block.ok.part holds22_10 0 1351 (by decide +kernel)))

theorem holds21_11 : Block.ok 20 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_8 1805 1955) (Block.part data22_9 0 1480))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1805 1955 (by decide +kernel)) (Block.ok.part holds22_9 0 1480 (by decide +kernel)))
