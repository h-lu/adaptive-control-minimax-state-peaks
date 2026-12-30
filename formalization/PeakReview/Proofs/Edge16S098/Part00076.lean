module

public import PeakReview.Proofs.Edge16S098.Part00069

/-! Terminal root 16. The kernel checks every transition on 160,770 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S098
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 1895 2043) (Block.part data16_11 0 3544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 1895 2043 (by decide +kernel)) (Block.ok.part holds16_11 0 3544 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 361 3577) (Block.part data16_10 0 1895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 361 3577 (by decide +kernel)) (Block.ok.part holds16_10 0 1895 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 2924 1014) (Block.add data16_8 (Block.part data16_9 0 361)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 2924 1014 (by decide +kernel)) (Block.ok.add holds16_8 (Block.ok.part holds16_9 0 361 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 1625 2313) (Block.part data16_7 0 2924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 1625 2313 (by decide +kernel)) (Block.ok.part holds16_7 0 2924 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 358 3580) (Block.part data16_6 0 1625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 358 3580 (by decide +kernel)) (Block.ok.part holds16_6 0 1625 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 3206 732) (Block.add data16_4 (Block.part data16_5 0 358)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 3206 732 (by decide +kernel)) (Block.ok.add holds16_4 (Block.ok.part holds16_5 0 358 (by decide +kernel))))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2014 1924) (Block.part data16_3 0 3206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2014 1924 (by decide +kernel)) (Block.ok.part holds16_3 0 3206 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 946 2992) (Block.part data16_2 0 2014))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 946 2992 (by decide +kernel)) (Block.ok.part holds16_2 0 2014 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 946 (by decide +kernel)))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_14 2517 1454) data15_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 2517 1454 (by decide +kernel)) holds15_15)

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_13 1104 2867) (Block.part data15_14 0 2517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 1104 2867 (by decide +kernel)) (Block.ok.part holds15_14 0 2517 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_11 3679 292) (Block.add data15_12 (Block.part data15_13 0 1104)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 3679 292 (by decide +kernel)) (Block.ok.add holds15_12 (Block.ok.part holds15_13 0 1104 (by decide +kernel))))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 2324 1647) (Block.part data15_11 0 3679))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 2324 1647 (by decide +kernel)) (Block.ok.part holds15_11 0 3679 (by decide +kernel)))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 905 3066) (Block.part data15_10 0 2324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 905 3066 (by decide +kernel)) (Block.ok.part holds15_10 0 2324 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 3441 530) (Block.add data15_8 (Block.part data15_9 0 905)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 3441 530 (by decide +kernel)) (Block.ok.add holds15_8 (Block.ok.part holds15_9 0 905 (by decide +kernel))))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 2073 1898) (Block.part data15_7 0 3441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 2073 1898 (by decide +kernel)) (Block.ok.part holds15_7 0 3441 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 772 3199) (Block.part data15_6 0 2073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 772 3199 (by decide +kernel)) (Block.ok.part holds15_6 0 2073 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 3463 508) (Block.add data15_4 (Block.part data15_5 0 772)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 3463 508 (by decide +kernel)) (Block.ok.add holds15_4 (Block.ok.part holds15_5 0 772 (by decide +kernel))))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2245 1726) (Block.part data15_3 0 3463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2245 1726 (by decide +kernel)) (Block.ok.part holds15_3 0 3463 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1021 2950) (Block.part data15_2 0 2245))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1021 2950 (by decide +kernel)) (Block.ok.part holds15_2 0 2245 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1021 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 2309 1491) data14_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 2309 1491 (by decide +kernel)) holds14_11)

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 905 2895) (Block.part data14_10 0 2309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 905 2895 (by decide +kernel)) (Block.ok.part holds14_10 0 2309 (by decide +kernel)))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 3256 544) (Block.add data14_8 (Block.part data14_9 0 905)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 3256 544 (by decide +kernel)) (Block.ok.add holds14_8 (Block.ok.part holds14_9 0 905 (by decide +kernel))))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 1831 1969) (Block.part data14_7 0 3256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 1831 1969 (by decide +kernel)) (Block.ok.part holds14_7 0 3256 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 485 3315) (Block.part data14_6 0 1831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 485 3315 (by decide +kernel)) (Block.ok.part holds14_6 0 1831 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 3122 678) (Block.add data14_4 (Block.part data14_5 0 485)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 3122 678 (by decide +kernel)) (Block.ok.add holds14_4 (Block.ok.part holds14_5 0 485 (by decide +kernel))))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1987 1813) (Block.part data14_3 0 3122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1987 1813 (by decide +kernel)) (Block.ok.part holds14_3 0 3122 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 948 2852) (Block.part data14_2 0 1987))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 948 2852 (by decide +kernel)) (Block.ok.part holds14_2 0 1987 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 948 (by decide +kernel)))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_7 3360 395) data13_8)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 3360 395 (by decide +kernel)) holds13_8)

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_6 3018 737) (Block.part data13_7 0 3360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 3018 737 (by decide +kernel)) (Block.ok.part holds13_7 0 3360 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 2665 1090) (Block.part data13_6 0 3018))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 2665 1090 (by decide +kernel)) (Block.ok.part holds13_6 0 3018 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 2179 1576) (Block.part data13_5 0 2665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 2179 1576 (by decide +kernel)) (Block.ok.part holds13_5 0 2665 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 1592 2163) (Block.part data13_4 0 2179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 1592 2163 (by decide +kernel)) (Block.ok.part holds13_4 0 2179 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1108 2647) (Block.part data13_3 0 1592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1108 2647 (by decide +kernel)) (Block.ok.part holds13_3 0 1592 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 574 3181) (Block.part data13_2 0 1108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 574 3181 (by decide +kernel)) (Block.ok.part holds13_2 0 1108 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 574 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 3622 179) data12_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 3622 179 (by decide +kernel)) holds12_7)

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 3267 534) (Block.part data12_6 0 3622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 3267 534 (by decide +kernel)) (Block.ok.part holds12_6 0 3622 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 2713 1088) (Block.part data12_5 0 3267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 2713 1088 (by decide +kernel)) (Block.ok.part holds12_5 0 3267 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 2037 1764) (Block.part data12_4 0 2713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2037 1764 (by decide +kernel)) (Block.ok.part holds12_4 0 2713 (by decide +kernel)))
