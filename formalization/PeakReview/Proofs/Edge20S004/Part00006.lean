module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S004.Data

/-! Terminal root 20. The kernel checks every transition on 163,419 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds35_0 : Block.ok 20 data35_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds34_0 : Block.ok 20 data34_0 :=
  Block.pass (b := data35_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds35_0

theorem holds33_0 : Block.ok 20 data33_0 :=
  Block.pass (b := data34_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds34_0

theorem holds32_0 : Block.ok 20 data32_0 :=
  Block.pass (b := data33_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds33_0

theorem holds31_1 : Block.ok 20 data31_1 :=
  Block.pass (b := (Block.part data32_0 1780 1709)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_0 1780 1709 (by decide +kernel))

theorem holds31_0 : Block.ok 20 data31_0 :=
  Block.pass (b := (Block.part data32_0 0 1780)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_0 0 1780 (by decide +kernel))

theorem holds30_1 : Block.ok 20 data30_1 :=
  Block.pass (b := (Block.add (Block.part data31_0 2428 307) data31_1)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_0 2428 307 (by decide +kernel)) holds31_1)

theorem holds30_0 : Block.ok 20 data30_0 :=
  Block.pass (b := (Block.part data31_0 0 2428)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 0 2428 (by decide +kernel))

theorem holds29_2 : Block.ok 20 data29_2 :=
  Block.pass (b := (Block.part data30_1 803 2549)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_1 803 2549 (by decide +kernel))

theorem holds29_1 : Block.ok 20 data29_1 :=
  Block.pass (b := (Block.add (Block.part data30_0 1902 1449) (Block.part data30_1 0 803))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_0 1902 1449 (by decide +kernel)) (Block.ok.part holds30_1 0 803 (by decide +kernel)))

theorem holds29_0 : Block.ok 20 data29_0 :=
  Block.pass (b := (Block.part data30_0 0 1902)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 0 1902 (by decide +kernel))

theorem holds28_2 : Block.ok 20 data28_2 :=
  Block.pass (b := (Block.add (Block.part data29_1 2576 252) data29_2)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_1 2576 252 (by decide +kernel)) holds29_2)

theorem holds28_1 : Block.ok 20 data28_1 :=
  Block.pass (b := (Block.add (Block.part data29_0 2435 392) (Block.part data29_1 0 2576))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_0 2435 392 (by decide +kernel)) (Block.ok.part holds29_1 0 2576 (by decide +kernel)))

theorem holds28_0 : Block.ok 20 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 2435)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 2435 (by decide +kernel))

theorem holds27_3 : Block.ok 20 data27_3 :=
  Block.pass (b := (Block.part data28_2 427 3225)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_2 427 3225 (by decide +kernel))

theorem holds27_2 : Block.ok 20 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_1 1203 2449) (Block.part data28_2 0 427))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 1203 2449 (by decide +kernel)) (Block.ok.part holds28_2 0 427 (by decide +kernel)))

theorem holds27_1 : Block.ok 20 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_0 2021 1630) (Block.part data28_1 0 1203))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 2021 1630 (by decide +kernel)) (Block.ok.part holds28_1 0 1203 (by decide +kernel)))

theorem holds27_0 : Block.ok 20 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 2021)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 2021 (by decide +kernel))

theorem holds26_5 : Block.ok 20 data26_5 :=
  Block.pass (b := (Block.part data27_3 632 2891)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_3 632 2891 (by decide +kernel))

theorem holds26_4 : Block.ok 20 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_2 1790 1732) (Block.part data27_3 0 632))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 1790 1732 (by decide +kernel)) (Block.ok.part holds27_3 0 632 (by decide +kernel)))

theorem holds26_3 : Block.ok 20 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_1 2547 975) (Block.part data27_2 0 1790))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 2547 975 (by decide +kernel)) (Block.ok.part holds27_2 0 1790 (by decide +kernel)))

theorem holds26_2 : Block.ok 20 data26_2 :=
  Block.pass (b := (Block.part data27_1 158 2389)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_1 158 2389 (by decide +kernel))

theorem holds26_1 : Block.ok 20 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 1433 2089) (Block.part data27_1 0 158))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 1433 2089 (by decide +kernel)) (Block.ok.part holds27_1 0 158 (by decide +kernel)))

theorem holds26_0 : Block.ok 20 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1433)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1433 (by decide +kernel))

theorem holds25_8 : Block.ok 20 data25_8 :=
  Block.pass (b := (Block.part data26_5 1039 2615)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_5 1039 2615 (by decide +kernel))

theorem holds25_7 : Block.ok 20 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_4 2181 1473) (Block.part data26_5 0 1039))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 2181 1473 (by decide +kernel)) (Block.ok.part holds26_5 0 1039 (by decide +kernel)))

theorem holds25_6 : Block.ok 20 data25_6 :=
  Block.pass (b := (Block.part data26_4 55 2126)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_4 55 2126 (by decide +kernel))

theorem holds25_5 : Block.ok 20 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_3 1046 2608) (Block.part data26_4 0 55))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 1046 2608 (by decide +kernel)) (Block.ok.part holds26_4 0 55 (by decide +kernel)))

theorem holds25_4 : Block.ok 20 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_2 1859 1795) (Block.part data26_3 0 1046))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 1859 1795 (by decide +kernel)) (Block.ok.part holds26_3 0 1046 (by decide +kernel)))

theorem holds25_3 : Block.ok 20 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_1 2961 693) (Block.part data26_2 0 1859))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 2961 693 (by decide +kernel)) (Block.ok.part holds26_2 0 1859 (by decide +kernel)))

theorem holds25_2 : Block.ok 20 data25_2 :=
  Block.pass (b := (Block.part data26_1 474 2487)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 474 2487 (by decide +kernel))

theorem holds25_1 : Block.ok 20 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 1586 2067) (Block.part data26_1 0 474))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 1586 2067 (by decide +kernel)) (Block.ok.part holds26_1 0 474 (by decide +kernel)))

theorem holds25_0 : Block.ok 20 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1586)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1586 (by decide +kernel))

theorem holds24_10 : Block.ok 20 data24_10 :=
  Block.pass (b := (Block.part data25_8 469 3228)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_8 469 3228 (by decide +kernel))

theorem holds24_9 : Block.ok 20 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_7 871 2825) (Block.part data25_8 0 469))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 871 2825 (by decide +kernel)) (Block.ok.part holds25_8 0 469 (by decide +kernel)))

theorem holds24_8 : Block.ok 20 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_6 1503 2193) (Block.part data25_7 0 871))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 1503 2193 (by decide +kernel)) (Block.ok.part holds25_7 0 871 (by decide +kernel)))

theorem holds24_7 : Block.ok 20 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_5 2015 1682) (Block.part data25_6 0 1503))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 2015 1682 (by decide +kernel)) (Block.ok.part holds25_6 0 1503 (by decide +kernel)))

theorem holds24_6 : Block.ok 20 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_4 2250 1446) (Block.part data25_5 0 2015))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 2250 1446 (by decide +kernel)) (Block.ok.part holds25_5 0 2015 (by decide +kernel)))

theorem holds24_5 : Block.ok 20 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_3 2440 1256) (Block.part data25_4 0 2250))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 2440 1256 (by decide +kernel)) (Block.ok.part holds25_4 0 2250 (by decide +kernel)))

theorem holds24_4 : Block.ok 20 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_2 3010 687) (Block.part data25_3 0 2440))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 3010 687 (by decide +kernel)) (Block.ok.part holds25_3 0 2440 (by decide +kernel)))

theorem holds24_3 : Block.ok 20 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_1 3426 270) (Block.part data25_2 0 3010))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 3426 270 (by decide +kernel)) (Block.ok.part holds25_2 0 3010 (by decide +kernel)))

theorem holds24_2 : Block.ok 20 data24_2 :=
  Block.pass (b := (Block.part data25_1 212 3214)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_1 212 3214 (by decide +kernel))

theorem holds24_1 : Block.ok 20 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 1422 2274) (Block.part data25_1 0 212))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 1422 2274 (by decide +kernel)) (Block.ok.part holds25_1 0 212 (by decide +kernel)))

theorem holds24_0 : Block.ok 20 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1422)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1422 (by decide +kernel))

theorem holds23_12 : Block.ok 20 data23_12 :=
  Block.pass (b := (Block.part data24_10 194 3831)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_10 194 3831 (by decide +kernel))

theorem holds23_11 : Block.ok 20 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_9 580 3445) (Block.part data24_10 0 194))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 580 3445 (by decide +kernel)) (Block.ok.part holds24_10 0 194 (by decide +kernel)))

theorem holds23_10 : Block.ok 20 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_8 972 3052) (Block.part data24_9 0 580))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 972 3052 (by decide +kernel)) (Block.ok.part holds24_9 0 580 (by decide +kernel)))
