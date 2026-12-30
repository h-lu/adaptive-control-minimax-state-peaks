module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S043.Data

/-! Terminal root 16. The kernel checks every transition on 162,814 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S043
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

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.part data28_0 1559 1103)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 1559 1103 (by decide +kernel))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.part data28_0 773 786)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 773 786 (by decide +kernel))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 773)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 773 (by decide +kernel))

theorem holds26_7 : Block.ok 16 data26_7 :=
  Block.pass (b := (Block.part data27_2 2871 899)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_2 2871 899 (by decide +kernel))

theorem holds26_6 : Block.ok 16 data26_6 :=
  Block.pass (b := (Block.part data27_2 1852 1019)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_2 1852 1019 (by decide +kernel))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.part data27_2 349 1503)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_2 349 1503 (by decide +kernel))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_1 2704 1065) (Block.part data27_2 0 349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 2704 1065 (by decide +kernel)) (Block.ok.part holds27_2 0 349 (by decide +kernel)))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.part data27_1 1325 1379)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_1 1325 1379 (by decide +kernel))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_0 3498 271) (Block.part data27_1 0 1325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 3498 271 (by decide +kernel)) (Block.ok.part holds27_1 0 1325 (by decide +kernel)))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.part data27_0 1686 1812)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 1686 1812 (by decide +kernel))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1686)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1686 (by decide +kernel))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.part data26_7 2773 1114)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_7 2773 1114 (by decide +kernel))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.part data26_7 1265 1508)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_7 1265 1508 (by decide +kernel))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_6 3860 27) (Block.part data26_7 0 1265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 3860 27 (by decide +kernel)) (Block.ok.part holds26_7 0 1265 (by decide +kernel)))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.part data26_6 2593 1267)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_6 2593 1267 (by decide +kernel))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.part data26_6 1410 1183)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_6 1410 1183 (by decide +kernel))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.part data26_6 180 1230)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_6 180 1230 (by decide +kernel))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_5 2294 1592) (Block.part data26_6 0 180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 2294 1592 (by decide +kernel)) (Block.ok.part holds26_6 0 180 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.part data26_5 126 2168)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_5 126 2168 (by decide +kernel))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_4 1580 2307) (Block.part data26_5 0 126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 1580 2307 (by decide +kernel)) (Block.ok.part holds26_5 0 126 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_3 2622 1265) (Block.part data26_4 0 1580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 2622 1265 (by decide +kernel)) (Block.ok.part holds26_4 0 1580 (by decide +kernel)))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_2 3441 445) (Block.part data26_3 0 2622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 3441 445 (by decide +kernel)) (Block.ok.part holds26_3 0 2622 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.part data26_2 561 2880)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_2 561 2880 (by decide +kernel))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_1 1602 2285) (Block.part data26_2 0 561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 1602 2285 (by decide +kernel)) (Block.ok.part holds26_2 0 561 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 2589 1297) (Block.part data26_1 0 1602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 2589 1297 (by decide +kernel)) (Block.ok.part holds26_1 0 1602 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 2589)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 2589 (by decide +kernel))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.part data25_14 1096 2780)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_14 1096 2780 (by decide +kernel))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_13 1746 2130) (Block.part data25_14 0 1096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 1746 2130 (by decide +kernel)) (Block.ok.part holds25_14 0 1096 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_12 2191 1685) (Block.part data25_13 0 1746))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 2191 1685 (by decide +kernel)) (Block.ok.part holds25_13 0 1746 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_11 2479 1397) (Block.part data25_12 0 2191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 2479 1397 (by decide +kernel)) (Block.ok.part holds25_12 0 2191 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_10 2839 1037) (Block.part data25_11 0 2479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 2839 1037 (by decide +kernel)) (Block.ok.part holds25_11 0 2479 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_9 3497 379) (Block.part data25_10 0 2839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 3497 379 (by decide +kernel)) (Block.ok.part holds25_10 0 2839 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.part data25_9 751 2746)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_9 751 2746 (by decide +kernel))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_8 1836 2040) (Block.part data25_9 0 751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 1836 2040 (by decide +kernel)) (Block.ok.part holds25_9 0 751 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_7 2862 1014) (Block.part data25_8 0 1836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 2862 1014 (by decide +kernel)) (Block.ok.part holds25_8 0 1836 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_6 3778 98) (Block.part data25_7 0 2862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 3778 98 (by decide +kernel)) (Block.ok.part holds25_7 0 2862 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.part data25_6 800 2978)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_6 800 2978 (by decide +kernel))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_5 1513 2363) (Block.part data25_6 0 800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 1513 2363 (by decide +kernel)) (Block.ok.part holds25_6 0 800 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_4 2064 1812) (Block.part data25_5 0 1513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 2064 1812 (by decide +kernel)) (Block.ok.part holds25_5 0 1513 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_3 2555 1321) (Block.part data25_4 0 2064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 2555 1321 (by decide +kernel)) (Block.ok.part holds25_4 0 2064 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 3155 721) (Block.part data25_3 0 2555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 3155 721 (by decide +kernel)) (Block.ok.part holds25_3 0 2555 (by decide +kernel)))
