module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S006.Data

/-! Terminal root 20. The kernel checks every transition on 165,171 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds34_0 : Block.ok 20 data34_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds33_0 : Block.ok 20 data33_0 :=
  Block.pass (b := data34_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds34_0

theorem holds32_0 : Block.ok 20 data32_0 :=
  Block.pass (b := data33_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds33_0

theorem holds31_0 : Block.ok 20 data31_0 :=
  Block.pass (b := data32_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds32_0

theorem holds30_1 : Block.ok 20 data30_1 :=
  Block.pass (b := (Block.part data31_0 1705 2198)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 1705 2198 (by decide +kernel))

theorem holds30_0 : Block.ok 20 data30_0 :=
  Block.pass (b := (Block.part data31_0 0 1705)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 0 1705 (by decide +kernel))

theorem holds29_1 : Block.ok 20 data29_1 :=
  Block.pass (b := (Block.add (Block.part data30_0 2780 130) data30_1)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_0 2780 130 (by decide +kernel)) holds30_1)

theorem holds29_0 : Block.ok 20 data29_0 :=
  Block.pass (b := (Block.part data30_0 0 2780)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 0 2780 (by decide +kernel))

theorem holds28_2 : Block.ok 20 data28_2 :=
  Block.pass (b := (Block.part data29_1 1902 2097)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_1 1902 2097 (by decide +kernel))

theorem holds28_1 : Block.ok 20 data28_1 :=
  Block.pass (b := (Block.add (Block.part data29_0 2823 1175) (Block.part data29_1 0 1902))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_0 2823 1175 (by decide +kernel)) (Block.ok.part holds29_1 0 1902 (by decide +kernel)))

theorem holds28_0 : Block.ok 20 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 2823)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 2823 (by decide +kernel))

theorem holds27_4 : Block.ok 20 data27_4 :=
  Block.pass (b := (Block.part data28_2 1998 1554)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_2 1998 1554 (by decide +kernel))

theorem holds27_3 : Block.ok 20 data27_3 :=
  Block.pass (b := (Block.part data28_2 978 1020)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_2 978 1020 (by decide +kernel))

theorem holds27_2 : Block.ok 20 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_1 2474 1078) (Block.part data28_2 0 978))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 2474 1078 (by decide +kernel)) (Block.ok.part holds28_2 0 978 (by decide +kernel)))

theorem holds27_1 : Block.ok 20 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_0 2925 627) (Block.part data28_1 0 2474))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 2925 627 (by decide +kernel)) (Block.ok.part holds28_1 0 2474 (by decide +kernel)))

theorem holds27_0 : Block.ok 20 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 2925)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 2925 (by decide +kernel))

theorem holds26_6 : Block.ok 20 data26_6 :=
  Block.pass (b := (Block.part data27_4 1397 2358)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_4 1397 2358 (by decide +kernel))

theorem holds26_5 : Block.ok 20 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_3 2791 964) (Block.part data27_4 0 1397))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 2791 964 (by decide +kernel)) (Block.ok.part holds27_4 0 1397 (by decide +kernel)))

theorem holds26_4 : Block.ok 20 data26_4 :=
  Block.pass (b := (Block.part data27_3 803 1988)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_3 803 1988 (by decide +kernel))

theorem holds26_3 : Block.ok 20 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_2 2564 1191) (Block.part data27_3 0 803))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 2564 1191 (by decide +kernel)) (Block.ok.part holds27_3 0 803 (by decide +kernel)))

theorem holds26_2 : Block.ok 20 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_1 2998 757) (Block.part data27_2 0 2564))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 2998 757 (by decide +kernel)) (Block.ok.part holds27_2 0 2564 (by decide +kernel)))

theorem holds26_1 : Block.ok 20 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 3218 537) (Block.part data27_1 0 2998))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 3218 537 (by decide +kernel)) (Block.ok.part holds27_1 0 2998 (by decide +kernel)))

theorem holds26_0 : Block.ok 20 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 3218)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 3218 (by decide +kernel))

theorem holds25_9 : Block.ok 20 data25_9 :=
  Block.pass (b := (Block.part data26_6 2210 1787)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_6 2210 1787 (by decide +kernel))

theorem holds25_8 : Block.ok 20 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_5 3179 817) (Block.part data26_6 0 2210))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 3179 817 (by decide +kernel)) (Block.ok.part holds26_6 0 2210 (by decide +kernel)))

theorem holds25_7 : Block.ok 20 data25_7 :=
  Block.pass (b := (Block.part data26_5 79 3100)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_5 79 3100 (by decide +kernel))

theorem holds25_6 : Block.ok 20 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_4 1123 2873) (Block.part data26_5 0 79))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 1123 2873 (by decide +kernel)) (Block.ok.part holds26_5 0 79 (by decide +kernel)))

theorem holds25_5 : Block.ok 20 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_3 2386 1611) (Block.part data26_4 0 1123))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 2386 1611 (by decide +kernel)) (Block.ok.part holds26_4 0 1123 (by decide +kernel)))

theorem holds25_4 : Block.ok 20 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_2 3734 262) (Block.part data26_3 0 2386))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 3734 262 (by decide +kernel)) (Block.ok.part holds26_3 0 2386 (by decide +kernel)))

theorem holds25_3 : Block.ok 20 data25_3 :=
  Block.pass (b := (Block.part data26_2 599 3135)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_2 599 3135 (by decide +kernel))

theorem holds25_2 : Block.ok 20 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_1 1266 2730) (Block.part data26_2 0 599))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 1266 2730 (by decide +kernel)) (Block.ok.part holds26_2 0 599 (by decide +kernel)))

theorem holds25_1 : Block.ok 20 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 2431 1565) (Block.part data26_1 0 1266))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 2431 1565 (by decide +kernel)) (Block.ok.part holds26_1 0 1266 (by decide +kernel)))

theorem holds25_0 : Block.ok 20 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 2431)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 2431 (by decide +kernel))

theorem holds24_11 : Block.ok 20 data24_11 :=
  Block.pass (b := (Block.part data25_9 1545 2377)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_9 1545 2377 (by decide +kernel))

theorem holds24_10 : Block.ok 20 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_8 3216 706) (Block.part data25_9 0 1545))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 3216 706 (by decide +kernel)) (Block.ok.part holds25_9 0 1545 (by decide +kernel)))

theorem holds24_9 : Block.ok 20 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_7 3700 221) (Block.part data25_8 0 3216))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 3700 221 (by decide +kernel)) (Block.ok.part holds25_8 0 3216 (by decide +kernel)))

theorem holds24_8 : Block.ok 20 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_6 3839 83) (Block.part data25_7 0 3700))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 3839 83 (by decide +kernel)) (Block.ok.part holds25_7 0 3700 (by decide +kernel)))

theorem holds24_7 : Block.ok 20 data24_7 :=
  Block.pass (b := (Block.part data25_6 152 3687)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_6 152 3687 (by decide +kernel))

theorem holds24_6 : Block.ok 20 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_5 858 3063) (Block.part data25_6 0 152))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 858 3063 (by decide +kernel)) (Block.ok.part holds25_6 0 152 (by decide +kernel)))

theorem holds24_5 : Block.ok 20 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_4 1493 2429) (Block.part data25_5 0 858))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 1493 2429 (by decide +kernel)) (Block.ok.part holds25_5 0 858 (by decide +kernel)))

theorem holds24_4 : Block.ok 20 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_3 1984 1938) (Block.part data25_4 0 1493))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 1984 1938 (by decide +kernel)) (Block.ok.part holds25_4 0 1493 (by decide +kernel)))

theorem holds24_3 : Block.ok 20 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 2172 1749) (Block.part data25_3 0 1984))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 2172 1749 (by decide +kernel)) (Block.ok.part holds25_3 0 1984 (by decide +kernel)))

theorem holds24_2 : Block.ok 20 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 2491 1431) (Block.part data25_2 0 2172))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2491 1431 (by decide +kernel)) (Block.ok.part holds25_2 0 2172 (by decide +kernel)))

theorem holds24_1 : Block.ok 20 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 3221 700) (Block.part data25_1 0 2491))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 3221 700 (by decide +kernel)) (Block.ok.part holds25_1 0 2491 (by decide +kernel)))

theorem holds24_0 : Block.ok 20 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 3221)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 3221 (by decide +kernel))
