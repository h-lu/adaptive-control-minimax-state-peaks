module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Press10.Data

/-! Terminal root 10. The kernel checks every transition on 158,928 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press10
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 10 := .inl (by decide)

theorem holds39_0 : Block.ok 10 data39_0 :=
  Block.pass (b := Block.empty) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds38_0 : Block.ok 10 data38_0 :=
  Block.pass (b := data39_0) (pressureRule 10 domain) domain
    (by decide +kernel)
    holds39_0

theorem holds37_0 : Block.ok 10 data37_0 :=
  Block.pass (b := data38_0) (pressureRule 10 domain) domain
    (by decide +kernel)
    holds38_0

theorem holds36_0 : Block.ok 10 data36_0 :=
  Block.pass (b := data37_0) (pressureRule 10 domain) domain
    (by decide +kernel)
    holds37_0

theorem holds35_1 : Block.ok 10 data35_1 :=
  Block.pass (b := (Block.part data36_0 1866 1907)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_0 1866 1907 (by decide +kernel))

theorem holds35_0 : Block.ok 10 data35_0 :=
  Block.pass (b := (Block.part data36_0 0 1866)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_0 0 1866 (by decide +kernel))

theorem holds34_1 : Block.ok 10 data34_1 :=
  Block.pass (b := (Block.part data35_1 157 2612)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_1 157 2612 (by decide +kernel))

theorem holds34_0 : Block.ok 10 data34_0 :=
  Block.pass (b := (Block.add data35_0 (Block.part data35_1 0 157))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add holds35_0 (Block.ok.part holds35_1 0 157 (by decide +kernel)))

theorem holds33_1 : Block.ok 10 data33_1 :=
  Block.pass (b := (Block.part data34_1 243 2819)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_1 243 2819 (by decide +kernel))

theorem holds33_0 : Block.ok 10 data33_0 :=
  Block.pass (b := (Block.add data34_0 (Block.part data34_1 0 243))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add holds34_0 (Block.ok.part holds34_1 0 243 (by decide +kernel)))

theorem holds32_2 : Block.ok 10 data32_2 :=
  Block.pass (b := (Block.part data33_1 1487 1937)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds33_1 1487 1937 (by decide +kernel))

theorem holds32_1 : Block.ok 10 data32_1 :=
  Block.pass (b := (Block.add (Block.part data33_0 2524 900) (Block.part data33_1 0 1487))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_0 2524 900 (by decide +kernel)) (Block.ok.part holds33_1 0 1487 (by decide +kernel)))

theorem holds32_0 : Block.ok 10 data32_0 :=
  Block.pass (b := (Block.part data33_0 0 2524)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds33_0 0 2524 (by decide +kernel))

theorem holds31_3 : Block.ok 10 data31_3 :=
  Block.pass (b := (Block.part data32_2 1132 1875)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_2 1132 1875 (by decide +kernel))

theorem holds31_2 : Block.ok 10 data31_2 :=
  Block.pass (b := (Block.add (Block.part data32_1 1840 1167) (Block.part data32_2 0 1132))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_1 1840 1167 (by decide +kernel)) (Block.ok.part holds32_2 0 1132 (by decide +kernel)))

theorem holds31_1 : Block.ok 10 data31_1 :=
  Block.pass (b := (Block.add (Block.part data32_0 2427 580) (Block.part data32_1 0 1840))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_0 2427 580 (by decide +kernel)) (Block.ok.part holds32_1 0 1840 (by decide +kernel)))

theorem holds31_0 : Block.ok 10 data31_0 :=
  Block.pass (b := (Block.part data32_0 0 2427)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_0 0 2427 (by decide +kernel))

theorem holds30_4 : Block.ok 10 data30_4 :=
  Block.pass (b := (Block.part data31_3 1041 2110)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_3 1041 2110 (by decide +kernel))

theorem holds30_3 : Block.ok 10 data30_3 :=
  Block.pass (b := (Block.add (Block.part data31_2 1733 1418) (Block.part data31_3 0 1041))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_2 1733 1418 (by decide +kernel)) (Block.ok.part holds31_3 0 1041 (by decide +kernel)))

theorem holds30_2 : Block.ok 10 data30_2 :=
  Block.pass (b := (Block.add (Block.part data31_1 2262 889) (Block.part data31_2 0 1733))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_1 2262 889 (by decide +kernel)) (Block.ok.part holds31_2 0 1733 (by decide +kernel)))

theorem holds30_1 : Block.ok 10 data30_1 :=
  Block.pass (b := (Block.add (Block.part data31_0 2648 502) (Block.part data31_1 0 2262))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_0 2648 502 (by decide +kernel)) (Block.ok.part holds31_1 0 2262 (by decide +kernel)))

theorem holds30_0 : Block.ok 10 data30_0 :=
  Block.pass (b := (Block.part data31_0 0 2648)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 0 2648 (by decide +kernel))

theorem holds29_4 : Block.ok 10 data29_4 :=
  Block.pass (b := (Block.part data30_4 737 2586)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_4 737 2586 (by decide +kernel))

theorem holds29_3 : Block.ok 10 data29_3 :=
  Block.pass (b := (Block.add (Block.part data30_3 911 2411) (Block.part data30_4 0 737))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_3 911 2411 (by decide +kernel)) (Block.ok.part holds30_4 0 737 (by decide +kernel)))

theorem holds29_2 : Block.ok 10 data29_2 :=
  Block.pass (b := (Block.add (Block.part data30_2 806 2516) (Block.part data30_3 0 911))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_2 806 2516 (by decide +kernel)) (Block.ok.part holds30_3 0 911 (by decide +kernel)))

theorem holds29_1 : Block.ok 10 data29_1 :=
  Block.pass (b := (Block.add (Block.part data30_1 488 2834) (Block.part data30_2 0 806))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_1 488 2834 (by decide +kernel)) (Block.ok.part holds30_2 0 806 (by decide +kernel)))

theorem holds29_0 : Block.ok 10 data29_0 :=
  Block.pass (b := (Block.add data30_0 (Block.part data30_1 0 488))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add holds30_0 (Block.ok.part holds30_1 0 488 (by decide +kernel)))

theorem holds28_4 : Block.ok 10 data28_4 :=
  Block.pass (b := (Block.part data29_4 611 3232)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_4 611 3232 (by decide +kernel))

theorem holds28_3 : Block.ok 10 data28_3 :=
  Block.pass (b := (Block.add (Block.part data29_3 858 2985) (Block.part data29_4 0 611))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_3 858 2985 (by decide +kernel)) (Block.ok.part holds29_4 0 611 (by decide +kernel)))

theorem holds28_2 : Block.ok 10 data28_2 :=
  Block.pass (b := (Block.add (Block.part data29_2 804 3039) (Block.part data29_3 0 858))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_2 804 3039 (by decide +kernel)) (Block.ok.part holds29_3 0 858 (by decide +kernel)))

theorem holds28_1 : Block.ok 10 data28_1 :=
  Block.pass (b := (Block.add (Block.part data29_1 441 3402) (Block.part data29_2 0 804))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_1 441 3402 (by decide +kernel)) (Block.ok.part holds29_2 0 804 (by decide +kernel)))

theorem holds28_0 : Block.ok 10 data28_0 :=
  Block.pass (b := (Block.add data29_0 (Block.part data29_1 0 441))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add holds29_0 (Block.ok.part holds29_1 0 441 (by decide +kernel)))

theorem holds27_4 : Block.ok 10 data27_4 :=
  Block.pass (b := (Block.part data28_4 312 3701)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_4 312 3701 (by decide +kernel))

theorem holds27_3 : Block.ok 10 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_3 413 3599) (Block.part data28_4 0 312))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_3 413 3599 (by decide +kernel)) (Block.ok.part holds28_4 0 312 (by decide +kernel)))

theorem holds27_2 : Block.ok 10 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_2 395 3618) (Block.part data28_3 0 413))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 395 3618 (by decide +kernel)) (Block.ok.part holds28_3 0 413 (by decide +kernel)))

theorem holds27_1 : Block.ok 10 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_1 178 3834) (Block.part data28_2 0 395))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 178 3834 (by decide +kernel)) (Block.ok.part holds28_2 0 395 (by decide +kernel)))

theorem holds27_0 : Block.ok 10 data27_0 :=
  Block.pass (b := (Block.add data28_0 (Block.part data28_1 0 178))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add holds28_0 (Block.ok.part holds28_1 0 178 (by decide +kernel)))

theorem holds26_3 : Block.ok 10 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_3 2880 738) data27_4)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 2880 738 (by decide +kernel)) holds27_4)

theorem holds26_2 : Block.ok 10 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_2 2019 1599) (Block.part data27_3 0 2880))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 2019 1599 (by decide +kernel)) (Block.ok.part holds27_3 0 2880 (by decide +kernel)))

theorem holds26_1 : Block.ok 10 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_1 1004 2614) (Block.part data27_2 0 2019))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 1004 2614 (by decide +kernel)) (Block.ok.part holds27_2 0 2019 (by decide +kernel)))

theorem holds26_0 : Block.ok 10 data26_0 :=
  Block.pass (b := (Block.add data27_0 (Block.part data27_1 0 1004))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add holds27_0 (Block.ok.part holds27_1 0 1004 (by decide +kernel)))

theorem holds25_2 : Block.ok 10 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_2 2817 788) data26_3)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 2817 788 (by decide +kernel)) holds26_3)

theorem holds25_1 : Block.ok 10 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_1 1551 2054) (Block.part data26_2 0 2817))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 1551 2054 (by decide +kernel)) (Block.ok.part holds26_2 0 2817 (by decide +kernel)))

theorem holds25_0 : Block.ok 10 data25_0 :=
  Block.pass (b := (Block.add data26_0 (Block.part data26_1 0 1551))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add holds26_0 (Block.ok.part holds26_1 0 1551 (by decide +kernel)))

theorem holds24_2 : Block.ok 10 data24_2 :=
  Block.pass (b := (Block.part data25_2 334 3374)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_2 334 3374 (by decide +kernel))

theorem holds24_1 : Block.ok 10 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_1 249 3459) (Block.part data25_2 0 334))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 249 3459 (by decide +kernel)) (Block.ok.part holds25_2 0 334 (by decide +kernel)))

theorem holds24_0 : Block.ok 10 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 249))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 249 (by decide +kernel)))

theorem holds23_2 : Block.ok 10 data23_2 :=
  Block.pass (b := (Block.part data24_2 108 3203)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_2 108 3203 (by decide +kernel))
