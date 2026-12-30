module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S046.Data

/-! Terminal root 16. The kernel checks every transition on 159,234 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S046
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

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.part data27_0 1038 952)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 1038 952 (by decide +kernel))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1038)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1038 (by decide +kernel))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.part data26_1 2235 1277)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 2235 1277 (by decide +kernel))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.part data26_1 1209 1026)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 1209 1026 (by decide +kernel))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_0 3320 191) (Block.part data26_1 0 1209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 3320 191 (by decide +kernel)) (Block.ok.part holds26_1 0 1209 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.part data26_0 1637 1683)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 1637 1683 (by decide +kernel))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1637)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1637 (by decide +kernel))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.part data25_4 566 2690)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_4 566 2690 (by decide +kernel))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_3 1662 1593) (Block.part data25_4 0 566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 1662 1593 (by decide +kernel)) (Block.ok.part holds25_4 0 566 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_2 2943 313) (Block.part data25_3 0 1662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 2943 313 (by decide +kernel)) (Block.ok.part holds25_3 0 1662 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.part data25_2 1277 1666)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_2 1277 1666 (by decide +kernel))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 2154 1101) (Block.part data25_2 0 1277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2154 1101 (by decide +kernel)) (Block.ok.part holds25_2 0 1277 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 2966 289) (Block.part data25_1 0 2154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2966 289 (by decide +kernel)) (Block.ok.part holds25_1 0 2154 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 2966)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 2966 (by decide +kernel))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.part data24_6 708 3170)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_6 708 3170 (by decide +kernel))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_5 1814 2064) (Block.part data24_6 0 708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1814 2064 (by decide +kernel)) (Block.ok.part holds24_6 0 708 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_4 3083 795) (Block.part data24_5 0 1814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 3083 795 (by decide +kernel)) (Block.ok.part holds24_5 0 1814 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.part data24_4 752 2331)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_4 752 2331 (by decide +kernel))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_3 2378 1500) (Block.part data24_4 0 752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 2378 1500 (by decide +kernel)) (Block.ok.part holds24_4 0 752 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.part data24_3 119 2259)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_3 119 2259 (by decide +kernel))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_2 1755 2123) (Block.part data24_3 0 119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1755 2123 (by decide +kernel)) (Block.ok.part holds24_3 0 119 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_1 3247 631) (Block.part data24_2 0 1755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 3247 631 (by decide +kernel)) (Block.ok.part holds24_2 0 1755 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.part data24_1 899 2348)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 899 2348 (by decide +kernel))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2397 1481) (Block.part data24_1 0 899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2397 1481 (by decide +kernel)) (Block.ok.part holds24_1 0 899 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2397)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2397 (by decide +kernel))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.part data23_10 755 3046)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_10 755 3046 (by decide +kernel))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_9 1540 2261) (Block.part data23_10 0 755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 1540 2261 (by decide +kernel)) (Block.ok.part holds23_10 0 755 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_8 2320 1480) (Block.part data23_9 0 1540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 2320 1480 (by decide +kernel)) (Block.ok.part holds23_9 0 1540 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_7 3200 601) (Block.part data23_8 0 2320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 3200 601 (by decide +kernel)) (Block.ok.part holds23_8 0 2320 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.part data23_7 394 2806)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_7 394 2806 (by decide +kernel))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_6 1493 2308) (Block.part data23_7 0 394))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 1493 2308 (by decide +kernel)) (Block.ok.part holds23_7 0 394 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_5 2441 1359) (Block.part data23_6 0 1493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2441 1359 (by decide +kernel)) (Block.ok.part holds23_6 0 1493 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_4 3444 357) (Block.part data23_5 0 2441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3444 357 (by decide +kernel)) (Block.ok.part holds23_5 0 2441 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.part data23_4 903 2541)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_4 903 2541 (by decide +kernel))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 2543 1258) (Block.part data23_4 0 903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2543 1258 (by decide +kernel)) (Block.ok.part holds23_4 0 903 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 3567 233) (Block.part data23_3 0 2543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3567 233 (by decide +kernel)) (Block.ok.part holds23_3 0 2543 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.part data23_2 751 2816)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 751 2816 (by decide +kernel))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 1765 2036) (Block.part data23_2 0 751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1765 2036 (by decide +kernel)) (Block.ok.part holds23_2 0 751 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2802 998) (Block.part data23_1 0 1765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2802 998 (by decide +kernel)) (Block.ok.part holds23_1 0 1765 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2802)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2802 (by decide +kernel))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.part data22_14 1204 2571)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_14 1204 2571 (by decide +kernel))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_13 2145 1630) (Block.part data22_14 0 1204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 2145 1630 (by decide +kernel)) (Block.ok.part holds22_14 0 1204 (by decide +kernel)))
