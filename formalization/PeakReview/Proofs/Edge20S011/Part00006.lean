module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S011.Data

/-! Terminal root 20. The kernel checks every transition on 156,811 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds30_0 : Block.ok 20 data30_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds29_0 : Block.ok 20 data29_0 :=
  Block.pass (b := data30_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds30_0

theorem holds28_0 : Block.ok 20 data28_0 :=
  Block.pass (b := data29_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds29_0

theorem holds27_1 : Block.ok 20 data27_1 :=
  Block.pass (b := (Block.part data28_0 581 760)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 581 760 (by decide +kernel))

theorem holds27_0 : Block.ok 20 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 581)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 581 (by decide +kernel))

theorem holds26_3 : Block.ok 20 data26_3 :=
  Block.pass (b := (Block.part data27_1 422 1928)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_1 422 1928 (by decide +kernel))

theorem holds26_2 : Block.ok 20 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_0 1711 639) (Block.part data27_1 0 422))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 1711 639 (by decide +kernel)) (Block.ok.part holds27_1 0 422 (by decide +kernel)))

theorem holds26_1 : Block.ok 20 data26_1 :=
  Block.pass (b := (Block.part data27_0 595 1116)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 595 1116 (by decide +kernel))

theorem holds26_0 : Block.ok 20 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 595)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 595 (by decide +kernel))

theorem holds25_5 : Block.ok 20 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_2 2812 231) data26_3)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 2812 231 (by decide +kernel)) holds26_3)

theorem holds25_4 : Block.ok 20 data25_4 :=
  Block.pass (b := (Block.part data26_2 643 2169)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_2 643 2169 (by decide +kernel))

theorem holds25_3 : Block.ok 20 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_1 1322 1721) (Block.part data26_2 0 643))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 1322 1721 (by decide +kernel)) (Block.ok.part holds26_2 0 643 (by decide +kernel)))

theorem holds25_2 : Block.ok 20 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_0 2075 968) (Block.part data26_1 0 1322))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 2075 968 (by decide +kernel)) (Block.ok.part holds26_1 0 1322 (by decide +kernel)))

theorem holds25_1 : Block.ok 20 data25_1 :=
  Block.pass (b := (Block.part data26_0 963 1112)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 963 1112 (by decide +kernel))

theorem holds25_0 : Block.ok 20 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 963)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 963 (by decide +kernel))

theorem holds24_8 : Block.ok 20 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_4 3288 251) data25_5)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 3288 251 (by decide +kernel)) holds25_5)

theorem holds24_7 : Block.ok 20 data24_7 :=
  Block.pass (b := (Block.part data25_4 893 2395)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_4 893 2395 (by decide +kernel))

theorem holds24_6 : Block.ok 20 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_3 2180 1359) (Block.part data25_4 0 893))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 2180 1359 (by decide +kernel)) (Block.ok.part holds25_4 0 893 (by decide +kernel)))

theorem holds24_5 : Block.ok 20 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_2 3085 454) (Block.part data25_3 0 2180))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 3085 454 (by decide +kernel)) (Block.ok.part holds25_3 0 2180 (by decide +kernel)))

theorem holds24_4 : Block.ok 20 data24_4 :=
  Block.pass (b := (Block.part data25_2 675 2410)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_2 675 2410 (by decide +kernel))

theorem holds24_3 : Block.ok 20 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_1 2217 1322) (Block.part data25_2 0 675))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2217 1322 (by decide +kernel)) (Block.ok.part holds25_2 0 675 (by decide +kernel)))

theorem holds24_2 : Block.ok 20 data24_2 :=
  Block.pass (b := (Block.part data25_1 161 2056)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_1 161 2056 (by decide +kernel))

theorem holds24_1 : Block.ok 20 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 1679 1860) (Block.part data25_1 0 161))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 1679 1860 (by decide +kernel)) (Block.ok.part holds25_1 0 161 (by decide +kernel)))

theorem holds24_0 : Block.ok 20 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1679)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1679 (by decide +kernel))

theorem holds23_11 : Block.ok 20 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_7 3638 23) data24_8)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 3638 23 (by decide +kernel)) holds24_8)

theorem holds23_10 : Block.ok 20 data23_10 :=
  Block.pass (b := (Block.part data24_7 496 3142)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_7 496 3142 (by decide +kernel))

theorem holds23_9 : Block.ok 20 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_6 1056 2606) (Block.part data24_7 0 496))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 1056 2606 (by decide +kernel)) (Block.ok.part holds24_7 0 496 (by decide +kernel)))

theorem holds23_8 : Block.ok 20 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_5 1865 1796) (Block.part data24_6 0 1056))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1865 1796 (by decide +kernel)) (Block.ok.part holds24_6 0 1056 (by decide +kernel)))

theorem holds23_7 : Block.ok 20 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_4 2519 1143) (Block.part data24_5 0 1865))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 2519 1143 (by decide +kernel)) (Block.ok.part holds24_5 0 1865 (by decide +kernel)))

theorem holds23_6 : Block.ok 20 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_3 3067 594) (Block.part data24_4 0 2519))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 3067 594 (by decide +kernel)) (Block.ok.part holds24_4 0 2519 (by decide +kernel)))

theorem holds23_5 : Block.ok 20 data23_5 :=
  Block.pass (b := (Block.part data24_3 246 2821)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_3 246 2821 (by decide +kernel))

theorem holds23_4 : Block.ok 20 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_2 1134 2528) (Block.part data24_3 0 246))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1134 2528 (by decide +kernel)) (Block.ok.part holds24_3 0 246 (by decide +kernel)))

theorem holds23_3 : Block.ok 20 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_1 2430 1231) (Block.part data24_2 0 1134))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 2430 1231 (by decide +kernel)) (Block.ok.part holds24_2 0 1134 (by decide +kernel)))

theorem holds23_2 : Block.ok 20 data23_2 :=
  Block.pass (b := (Block.part data24_1 571 1859)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 571 1859 (by decide +kernel))

theorem holds23_1 : Block.ok 20 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2182 1479) (Block.part data24_1 0 571))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2182 1479 (by decide +kernel)) (Block.ok.part holds24_1 0 571 (by decide +kernel)))

theorem holds23_0 : Block.ok 20 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2182)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2182 (by decide +kernel))

theorem holds22_14 : Block.ok 20 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_10 3392 359) data23_11)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 3392 359 (by decide +kernel)) holds23_11)

theorem holds22_13 : Block.ok 20 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_9 3732 19) (Block.part data23_10 0 3392))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 3732 19 (by decide +kernel)) (Block.ok.part holds23_10 0 3392 (by decide +kernel)))

theorem holds22_12 : Block.ok 20 data22_12 :=
  Block.pass (b := (Block.part data23_9 527 3205)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_9 527 3205 (by decide +kernel))

theorem holds22_11 : Block.ok 20 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_8 1467 2284) (Block.part data23_9 0 527))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 1467 2284 (by decide +kernel)) (Block.ok.part holds23_9 0 527 (by decide +kernel)))

theorem holds22_10 : Block.ok 20 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_7 2117 1634) (Block.part data23_8 0 1467))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 2117 1634 (by decide +kernel)) (Block.ok.part holds23_8 0 1467 (by decide +kernel)))

theorem holds22_9 : Block.ok 20 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_6 2463 1288) (Block.part data23_7 0 2117))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 2463 1288 (by decide +kernel)) (Block.ok.part holds23_7 0 2117 (by decide +kernel)))

theorem holds22_8 : Block.ok 20 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_5 2592 1160) (Block.part data23_6 0 2463))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2592 1160 (by decide +kernel)) (Block.ok.part holds23_6 0 2463 (by decide +kernel)))

theorem holds22_7 : Block.ok 20 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_4 3095 656) (Block.part data23_5 0 2592))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3095 656 (by decide +kernel)) (Block.ok.part holds23_5 0 2592 (by decide +kernel)))

theorem holds22_6 : Block.ok 20 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_3 3670 81) (Block.part data23_4 0 3095))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 3670 81 (by decide +kernel)) (Block.ok.part holds23_4 0 3095 (by decide +kernel)))

theorem holds22_5 : Block.ok 20 data22_5 :=
  Block.pass (b := (Block.part data23_3 762 2908)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_3 762 2908 (by decide +kernel))
