module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S109.Data

/-! Terminal root 16. The kernel checks every transition on 153,513 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S109
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds32_0 : Block.ok 16 data32_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds31_0 : Block.ok 16 data31_0 :=
  Block.pass (b := data32_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds32_0

theorem holds30_1 : Block.ok 16 data30_1 :=
  Block.pass (b := (Block.part data31_0 339 745)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 339 745 (by decide +kernel))

theorem holds30_0 : Block.ok 16 data30_0 :=
  Block.pass (b := (Block.part data31_0 0 339)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 0 339 (by decide +kernel))

theorem holds29_2 : Block.ok 16 data29_2 :=
  Block.pass (b := (Block.part data30_1 703 1599)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_1 703 1599 (by decide +kernel))

theorem holds29_1 : Block.ok 16 data29_1 :=
  Block.pass (b := (Block.add (Block.part data30_0 1387 914) (Block.part data30_1 0 703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_0 1387 914 (by decide +kernel)) (Block.ok.part holds30_1 0 703 (by decide +kernel)))

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := (Block.part data30_0 0 1387)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 0 1387 (by decide +kernel))

theorem holds28_3 : Block.ok 16 data28_3 :=
  Block.pass (b := (Block.part data29_2 890 2368)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_2 890 2368 (by decide +kernel))

theorem holds28_2 : Block.ok 16 data28_2 :=
  Block.pass (b := (Block.add (Block.part data29_1 1487 1771) (Block.part data29_2 0 890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_1 1487 1771 (by decide +kernel)) (Block.ok.part holds29_2 0 890 (by decide +kernel)))

theorem holds28_1 : Block.ok 16 data28_1 :=
  Block.pass (b := (Block.add (Block.part data29_0 2166 1092) (Block.part data29_1 0 1487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_0 2166 1092 (by decide +kernel)) (Block.ok.part holds29_1 0 1487 (by decide +kernel)))

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 2166)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 2166 (by decide +kernel))

theorem holds27_5 : Block.ok 16 data27_5 :=
  Block.pass (b := (Block.part data28_3 1196 2318)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_3 1196 2318 (by decide +kernel))

theorem holds27_4 : Block.ok 16 data27_4 :=
  Block.pass (b := (Block.add (Block.part data28_2 2227 1287) (Block.part data28_3 0 1196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 2227 1287 (by decide +kernel)) (Block.ok.part holds28_3 0 1196 (by decide +kernel)))

theorem holds27_3 : Block.ok 16 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_1 3136 378) (Block.part data28_2 0 2227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 3136 378 (by decide +kernel)) (Block.ok.part holds28_2 0 2227 (by decide +kernel)))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.part data28_1 593 2543)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_1 593 2543 (by decide +kernel))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_0 1720 1794) (Block.part data28_1 0 593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 1720 1794 (by decide +kernel)) (Block.ok.part holds28_1 0 593 (by decide +kernel)))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 1720)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 1720 (by decide +kernel))

theorem holds26_6 : Block.ok 16 data26_6 :=
  Block.pass (b := (Block.part data27_5 615 3073)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_5 615 3073 (by decide +kernel))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_4 1067 2621) (Block.part data27_5 0 615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 1067 2621 (by decide +kernel)) (Block.ok.part holds27_5 0 615 (by decide +kernel)))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_3 1112 2576) (Block.part data27_4 0 1067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 1112 2576 (by decide +kernel)) (Block.ok.part holds27_4 0 1067 (by decide +kernel)))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_2 1007 2681) (Block.part data27_3 0 1112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 1007 2681 (by decide +kernel)) (Block.ok.part holds27_3 0 1112 (by decide +kernel)))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_1 1305 2383) (Block.part data27_2 0 1007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 1305 2383 (by decide +kernel)) (Block.ok.part holds27_2 0 1007 (by decide +kernel)))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 2041 1646) (Block.part data27_1 0 1305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 2041 1646 (by decide +kernel)) (Block.ok.part holds27_1 0 1305 (by decide +kernel)))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 2041)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 2041 (by decide +kernel))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.part data26_6 414 3273)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_6 414 3273 (by decide +kernel))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_5 326 3361) (Block.part data26_6 0 414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 326 3361 (by decide +kernel)) (Block.ok.part holds26_6 0 414 (by decide +kernel)))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_3 3480 207) (Block.add data26_4 (Block.part data26_5 0 326)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 3480 207 (by decide +kernel)) (Block.ok.add holds26_4 (Block.ok.part holds26_5 0 326 (by decide +kernel))))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_2 2913 773) (Block.part data26_3 0 3480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 2913 773 (by decide +kernel)) (Block.ok.part holds26_3 0 3480 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_1 2611 1076) (Block.part data26_2 0 2913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 2611 1076 (by decide +kernel)) (Block.ok.part holds26_2 0 2913 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 2629 1057) (Block.part data26_1 0 2611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 2629 1057 (by decide +kernel)) (Block.ok.part holds26_1 0 2611 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 2629)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 2629 (by decide +kernel))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.part data25_6 709 3020)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_6 709 3020 (by decide +kernel))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_5 750 2978) (Block.part data25_6 0 709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 750 2978 (by decide +kernel)) (Block.ok.part holds25_6 0 709 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_4 97 3631) (Block.part data25_5 0 750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 97 3631 (by decide +kernel)) (Block.ok.part holds25_5 0 750 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 3201 527) (Block.add data25_3 (Block.part data25_4 0 97)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 3201 527 (by decide +kernel)) (Block.ok.add holds25_3 (Block.ok.part holds25_4 0 97 (by decide +kernel))))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 2739 989) (Block.part data25_2 0 3201))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2739 989 (by decide +kernel)) (Block.ok.part holds25_2 0 3201 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 2714 1014) (Block.part data25_1 0 2739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2714 1014 (by decide +kernel)) (Block.ok.part holds25_1 0 2739 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 2714)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 2714 (by decide +kernel))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.part data24_6 783 2755)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_6 783 2755 (by decide +kernel))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_5 1348 2190) (Block.part data24_6 0 783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1348 2190 (by decide +kernel)) (Block.ok.part holds24_6 0 783 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_4 1524 2014) (Block.part data24_5 0 1348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1524 2014 (by decide +kernel)) (Block.ok.part holds24_5 0 1348 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 1533 2005) (Block.part data24_4 0 1524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 1533 2005 (by decide +kernel)) (Block.ok.part holds24_4 0 1524 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 1515 2023) (Block.part data24_3 0 1533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1515 2023 (by decide +kernel)) (Block.ok.part holds24_3 0 1533 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 1718 1820) (Block.part data24_2 0 1515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 1718 1820 (by decide +kernel)) (Block.ok.part holds24_2 0 1515 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2272 1266) (Block.part data24_1 0 1718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2272 1266 (by decide +kernel)) (Block.ok.part holds24_1 0 1718 (by decide +kernel)))
