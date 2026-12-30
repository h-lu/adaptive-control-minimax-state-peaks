module

public import PeakReview.Proofs.Edge20S013.Part00083

/-! Terminal root 20. The kernel checks every transition on 118,778 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_6 : Block.ok 20 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_8 992 2839) (Block.part data8_9 0 2334))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 992 2839 (by decide +kernel)) (Block.ok.part holds8_9 0 2334 (by decide +kernel)))

theorem holds7_5 : Block.ok 20 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_6 3469 362) (Block.add data8_7 (Block.part data8_8 0 992)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 3469 362 (by decide +kernel)) (Block.ok.add holds8_7 (Block.ok.part holds8_8 0 992 (by decide +kernel))))

theorem holds7_4 : Block.ok 20 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_5 2103 1728) (Block.part data8_6 0 3469))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2103 1728 (by decide +kernel)) (Block.ok.part holds8_6 0 3469 (by decide +kernel)))

theorem holds7_3 : Block.ok 20 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_4 679 3153) (Block.part data8_5 0 2103))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 679 3153 (by decide +kernel)) (Block.ok.part holds8_5 0 2103 (by decide +kernel)))

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 3049 782) (Block.add data8_3 (Block.part data8_4 0 679)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 3049 782 (by decide +kernel)) (Block.ok.add holds8_3 (Block.ok.part holds8_4 0 679 (by decide +kernel))))

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 1581 2250) (Block.part data8_2 0 3049))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1581 2250 (by decide +kernel)) (Block.ok.part holds8_2 0 3049 (by decide +kernel)))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 1581))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 1581 (by decide +kernel)))

theorem holds6_6 : Block.ok 20 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_9 1641 2088) data7_10)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 1641 2088 (by decide +kernel)) holds7_10)

theorem holds6_5 : Block.ok 20 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_7 3377 352) (Block.add data7_8 (Block.part data7_9 0 1641)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3377 352 (by decide +kernel)) (Block.ok.add holds7_8 (Block.ok.part holds7_9 0 1641 (by decide +kernel))))

theorem holds6_4 : Block.ok 20 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_6 1304 2425) (Block.part data7_7 0 3377))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 1304 2425 (by decide +kernel)) (Block.ok.part holds7_7 0 3377 (by decide +kernel)))

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_4 2936 793) (Block.add data7_5 (Block.part data7_6 0 1304)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2936 793 (by decide +kernel)) (Block.ok.add holds7_5 (Block.ok.part holds7_6 0 1304 (by decide +kernel))))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_3 837 2892) (Block.part data7_4 0 2936))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 837 2892 (by decide +kernel)) (Block.ok.part holds7_4 0 2936 (by decide +kernel)))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 2303 1426) (Block.add data7_2 (Block.part data7_3 0 837)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2303 1426 (by decide +kernel)) (Block.ok.add holds7_2 (Block.ok.part holds7_3 0 837 (by decide +kernel))))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 2303))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 2303 (by decide +kernel)))

theorem holds5_4 : Block.ok 20 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_5 2402 1525) data6_6)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2402 1525 (by decide +kernel)) holds6_6)

theorem holds5_3 : Block.ok 20 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_4 865 3062) (Block.part data6_5 0 2402))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 865 3062 (by decide +kernel)) (Block.ok.part holds6_5 0 2402 (by decide +kernel)))

theorem holds5_2 : Block.ok 20 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 3153 774) (Block.add data6_3 (Block.part data6_4 0 865)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 3153 774 (by decide +kernel)) (Block.ok.add holds6_3 (Block.ok.part holds6_4 0 865 (by decide +kernel))))

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 1530 2397) (Block.part data6_2 0 3153))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1530 2397 (by decide +kernel)) (Block.ok.part holds6_2 0 3153 (by decide +kernel)))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 1530))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 1530 (by decide +kernel)))

theorem holds4_3 : Block.ok 20 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 2701 941) data5_4)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2701 941 (by decide +kernel)) holds5_4)

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 1863 1779) (Block.part data5_3 0 2701))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1863 1779 (by decide +kernel)) (Block.ok.part holds5_3 0 2701 (by decide +kernel)))

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 951 2691) (Block.part data5_2 0 1863))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 951 2691 (by decide +kernel)) (Block.ok.part holds5_2 0 1863 (by decide +kernel)))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 951))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 951 (by decide +kernel)))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 2276 940) data4_3)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2276 940 (by decide +kernel)) holds4_3)

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 1303 1914) (Block.part data4_2 0 2276))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1303 1914 (by decide +kernel)) (Block.ok.part holds4_2 0 2276 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 1303))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 1303 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.part data3_2 519 3357)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 519 3357 (by decide +kernel))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 330 3546) (Block.part data3_2 0 519))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 330 3546 (by decide +kernel)) (Block.ok.part holds3_2 0 519 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 330))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 330 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 1649 1717) data2_2)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 1649 1717 (by decide +kernel)) holds2_2)

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 1649))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 1649 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3604 96) data1_1)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3604 96 (by decide +kernel)) holds1_1)

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3604)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3604 (by decide +kernel))
