module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S007.Data

/-! Terminal root 20. The kernel checks every transition on 156,719 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds35_0 : Block.ok 20 data35_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds34_1 : Block.ok 20 data34_1 :=
  Block.pass (b := (Block.part data35_0 74 87)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_0 74 87 (by decide +kernel))

theorem holds34_0 : Block.ok 20 data34_0 :=
  Block.pass (b := (Block.part data35_0 0 74)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_0 0 74 (by decide +kernel))

theorem holds33_4 : Block.ok 20 data33_4 :=
  Block.pass (b := (Block.part data34_1 2419 1262)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_1 2419 1262 (by decide +kernel))

theorem holds33_3 : Block.ok 20 data33_3 :=
  Block.pass (b := (Block.part data34_1 1044 1375)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_1 1044 1375 (by decide +kernel))

theorem holds33_2 : Block.ok 20 data33_2 :=
  Block.pass (b := (Block.add (Block.part data34_0 3120 560) (Block.part data34_1 0 1044))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_0 3120 560 (by decide +kernel)) (Block.ok.part holds34_1 0 1044 (by decide +kernel)))

theorem holds33_1 : Block.ok 20 data33_1 :=
  Block.pass (b := (Block.part data34_0 1677 1443)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_0 1677 1443 (by decide +kernel))

theorem holds33_0 : Block.ok 20 data33_0 :=
  Block.pass (b := (Block.part data34_0 0 1677)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_0 0 1677 (by decide +kernel))

theorem holds32_5 : Block.ok 20 data32_5 :=
  Block.pass (b := (Block.part data33_4 684 2673)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds33_4 684 2673 (by decide +kernel))

theorem holds32_4 : Block.ok 20 data32_4 :=
  Block.pass (b := (Block.add (Block.part data33_3 1138 2218) (Block.part data33_4 0 684))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_3 1138 2218 (by decide +kernel)) (Block.ok.part holds33_4 0 684 (by decide +kernel)))

theorem holds32_3 : Block.ok 20 data32_3 :=
  Block.pass (b := (Block.add (Block.part data33_2 1538 1819) (Block.part data33_3 0 1138))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_2 1538 1819 (by decide +kernel)) (Block.ok.part holds33_3 0 1138 (by decide +kernel)))

theorem holds32_2 : Block.ok 20 data32_2 :=
  Block.pass (b := (Block.add (Block.part data33_1 2115 1241) (Block.part data33_2 0 1538))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_1 2115 1241 (by decide +kernel)) (Block.ok.part holds33_2 0 1538 (by decide +kernel)))

theorem holds32_1 : Block.ok 20 data32_1 :=
  Block.pass (b := (Block.add (Block.part data33_0 2790 566) (Block.part data33_1 0 2115))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_0 2790 566 (by decide +kernel)) (Block.ok.part holds33_1 0 2115 (by decide +kernel)))

theorem holds32_0 : Block.ok 20 data32_0 :=
  Block.pass (b := (Block.part data33_0 0 2790)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds33_0 0 2790 (by decide +kernel))

theorem holds31_6 : Block.ok 20 data31_6 :=
  Block.pass (b := (Block.part data32_5 104 3542)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_5 104 3542 (by decide +kernel))

theorem holds31_5 : Block.ok 20 data31_5 :=
  Block.pass (b := (Block.add (Block.part data32_4 379 3266) (Block.part data32_5 0 104))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_4 379 3266 (by decide +kernel)) (Block.ok.part holds32_5 0 104 (by decide +kernel)))

theorem holds31_4 : Block.ok 20 data31_4 :=
  Block.pass (b := (Block.add (Block.part data32_3 871 2775) (Block.part data32_4 0 379))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_3 871 2775 (by decide +kernel)) (Block.ok.part holds32_4 0 379 (by decide +kernel)))

theorem holds31_3 : Block.ok 20 data31_3 :=
  Block.pass (b := (Block.add (Block.part data32_2 1472 2173) (Block.part data32_3 0 871))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_2 1472 2173 (by decide +kernel)) (Block.ok.part holds32_3 0 871 (by decide +kernel)))

theorem holds31_2 : Block.ok 20 data31_2 :=
  Block.pass (b := (Block.add (Block.part data32_1 2407 1239) (Block.part data32_2 0 1472))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_1 2407 1239 (by decide +kernel)) (Block.ok.part holds32_2 0 1472 (by decide +kernel)))

theorem holds31_1 : Block.ok 20 data31_1 :=
  Block.pass (b := (Block.add (Block.part data32_0 3052 593) (Block.part data32_1 0 2407))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_0 3052 593 (by decide +kernel)) (Block.ok.part holds32_1 0 2407 (by decide +kernel)))

theorem holds31_0 : Block.ok 20 data31_0 :=
  Block.pass (b := (Block.part data32_0 0 3052)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_0 0 3052 (by decide +kernel))

theorem holds30_7 : Block.ok 20 data30_7 :=
  Block.pass (b := (Block.part data31_6 313 3398)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_6 313 3398 (by decide +kernel))

theorem holds30_6 : Block.ok 20 data30_6 :=
  Block.pass (b := (Block.add (Block.part data31_5 342 3368) (Block.part data31_6 0 313))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_5 342 3368 (by decide +kernel)) (Block.ok.part holds31_6 0 313 (by decide +kernel)))

theorem holds30_5 : Block.ok 20 data30_5 :=
  Block.pass (b := (Block.add (Block.part data31_4 533 3177) (Block.part data31_5 0 342))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_4 533 3177 (by decide +kernel)) (Block.ok.part holds31_5 0 342 (by decide +kernel)))

theorem holds30_4 : Block.ok 20 data30_4 :=
  Block.pass (b := (Block.add (Block.part data31_3 895 2815) (Block.part data31_4 0 533))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_3 895 2815 (by decide +kernel)) (Block.ok.part holds31_4 0 533 (by decide +kernel)))

theorem holds30_3 : Block.ok 20 data30_3 :=
  Block.pass (b := (Block.add (Block.part data31_2 1476 2234) (Block.part data31_3 0 895))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_2 1476 2234 (by decide +kernel)) (Block.ok.part holds31_3 0 895 (by decide +kernel)))

theorem holds30_2 : Block.ok 20 data30_2 :=
  Block.pass (b := (Block.add (Block.part data31_1 2336 1374) (Block.part data31_2 0 1476))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_1 2336 1374 (by decide +kernel)) (Block.ok.part holds31_2 0 1476 (by decide +kernel)))

theorem holds30_1 : Block.ok 20 data30_1 :=
  Block.pass (b := (Block.add (Block.part data31_0 2966 744) (Block.part data31_1 0 2336))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_0 2966 744 (by decide +kernel)) (Block.ok.part holds31_1 0 2336 (by decide +kernel)))

theorem holds30_0 : Block.ok 20 data30_0 :=
  Block.pass (b := (Block.part data31_0 0 2966)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 0 2966 (by decide +kernel))

theorem holds29_8 : Block.ok 20 data29_8 :=
  Block.pass (b := (Block.part data30_7 180 3380)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_7 180 3380 (by decide +kernel))

theorem holds29_7 : Block.ok 20 data29_7 :=
  Block.pass (b := (Block.add (Block.part data30_6 46 3514) (Block.part data30_7 0 180))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_6 46 3514 (by decide +kernel)) (Block.ok.part holds30_7 0 180 (by decide +kernel)))

theorem holds29_6 : Block.ok 20 data29_6 :=
  Block.pass (b := (Block.add (Block.part data30_5 219 3341) (Block.part data30_6 0 46))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_5 219 3341 (by decide +kernel)) (Block.ok.part holds30_6 0 46 (by decide +kernel)))

theorem holds29_5 : Block.ok 20 data29_5 :=
  Block.pass (b := (Block.add (Block.part data30_4 551 3009) (Block.part data30_5 0 219))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_4 551 3009 (by decide +kernel)) (Block.ok.part holds30_5 0 219 (by decide +kernel)))

theorem holds29_4 : Block.ok 20 data29_4 :=
  Block.pass (b := (Block.add (Block.part data30_3 1061 2499) (Block.part data30_4 0 551))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_3 1061 2499 (by decide +kernel)) (Block.ok.part holds30_4 0 551 (by decide +kernel)))

theorem holds29_3 : Block.ok 20 data29_3 :=
  Block.pass (b := (Block.add (Block.part data30_2 1878 1682) (Block.part data30_3 0 1061))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_2 1878 1682 (by decide +kernel)) (Block.ok.part holds30_3 0 1061 (by decide +kernel)))

theorem holds29_2 : Block.ok 20 data29_2 :=
  Block.pass (b := (Block.add (Block.part data30_1 2625 935) (Block.part data30_2 0 1878))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_1 2625 935 (by decide +kernel)) (Block.ok.part holds30_2 0 1878 (by decide +kernel)))

theorem holds29_1 : Block.ok 20 data29_1 :=
  Block.pass (b := (Block.add (Block.part data30_0 3085 474) (Block.part data30_1 0 2625))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_0 3085 474 (by decide +kernel)) (Block.ok.part holds30_1 0 2625 (by decide +kernel)))

theorem holds29_0 : Block.ok 20 data29_0 :=
  Block.pass (b := (Block.part data30_0 0 3085)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 0 3085 (by decide +kernel))

theorem holds28_8 : Block.ok 20 data28_8 :=
  Block.pass (b := (Block.add (Block.part data29_7 3219 425) data29_8)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_7 3219 425 (by decide +kernel)) holds29_8)

theorem holds28_7 : Block.ok 20 data28_7 :=
  Block.pass (b := (Block.add (Block.part data29_6 2665 978) (Block.part data29_7 0 3219))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_6 2665 978 (by decide +kernel)) (Block.ok.part holds29_7 0 3219 (by decide +kernel)))

theorem holds28_6 : Block.ok 20 data28_6 :=
  Block.pass (b := (Block.add (Block.part data29_5 2383 1261) (Block.part data29_6 0 2665))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_5 2383 1261 (by decide +kernel)) (Block.ok.part holds29_6 0 2665 (by decide +kernel)))

theorem holds28_5 : Block.ok 20 data28_5 :=
  Block.pass (b := (Block.add (Block.part data29_4 2255 1389) (Block.part data29_5 0 2383))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_4 2255 1389 (by decide +kernel)) (Block.ok.part holds29_5 0 2383 (by decide +kernel)))

theorem holds28_4 : Block.ok 20 data28_4 :=
  Block.pass (b := (Block.add (Block.part data29_3 2513 1130) (Block.part data29_4 0 2255))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_3 2513 1130 (by decide +kernel)) (Block.ok.part holds29_4 0 2255 (by decide +kernel)))

theorem holds28_3 : Block.ok 20 data28_3 :=
  Block.pass (b := (Block.add (Block.part data29_2 3018 626) (Block.part data29_3 0 2513))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_2 3018 626 (by decide +kernel)) (Block.ok.part holds29_3 0 2513 (by decide +kernel)))
