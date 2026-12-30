module

public import PeakReview.Proofs.Edge16S008.Part00006

/-! Terminal root 16. The kernel checks every transition on 147,703 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 1307 2274) (Block.part data15_4 0 1857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 1307 2274 (by decide +kernel)) (Block.ok.part holds15_4 0 1857 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 918 2664) (Block.part data15_3 0 1307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 918 2664 (by decide +kernel)) (Block.ok.part holds15_3 0 1307 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 498 3083) (Block.part data15_2 0 918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 498 3083 (by decide +kernel)) (Block.ok.part holds15_2 0 918 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 498 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_5 3040 500) data14_6)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 3040 500 (by decide +kernel)) holds14_6)

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 2421 1119) (Block.part data14_5 0 3040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 2421 1119 (by decide +kernel)) (Block.ok.part holds14_5 0 3040 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 1758 1782) (Block.part data14_4 0 2421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 1758 1782 (by decide +kernel)) (Block.ok.part holds14_4 0 2421 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1177 2363) (Block.part data14_3 0 1758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1177 2363 (by decide +kernel)) (Block.ok.part holds14_3 0 1758 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 542 2998) (Block.part data14_2 0 1177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 542 2998 (by decide +kernel)) (Block.ok.part holds14_2 0 1177 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 542 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 2988 415) data13_5)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 2988 415 (by decide +kernel)) holds13_5)

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2326 1077) (Block.part data13_4 0 2988))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2326 1077 (by decide +kernel)) (Block.ok.part holds13_4 0 2988 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1569 1835) (Block.part data13_3 0 2326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1569 1835 (by decide +kernel)) (Block.ok.part holds13_3 0 2326 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 879 2524) (Block.part data13_2 0 1569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 879 2524 (by decide +kernel)) (Block.ok.part holds13_2 0 1569 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 879 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.part data12_4 192 3352)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_4 192 3352 (by decide +kernel))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 125 3419) (Block.part data12_4 0 192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 125 3419 (by decide +kernel)) (Block.ok.part holds12_4 0 192 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 52 3492) (Block.part data12_3 0 125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 52 3492 (by decide +kernel)) (Block.ok.part holds12_3 0 125 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 68 3476) (Block.part data12_2 0 52))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 68 3476 (by decide +kernel)) (Block.ok.part holds12_2 0 52 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 68))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 68 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_4 89 3576)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 89 3576 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_3 63 3602) (Block.part data11_4 0 89))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 63 3602 (by decide +kernel)) (Block.ok.part holds11_4 0 89 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_2 24 3641) (Block.part data11_3 0 63))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 24 3641 (by decide +kernel)) (Block.ok.part holds11_3 0 63 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 3650 14) (Block.add data11_1 (Block.part data11_2 0 24)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3650 14 (by decide +kernel)) (Block.ok.add holds11_1 (Block.ok.part holds11_2 0 24 (by decide +kernel))))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 3650)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 3650 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_4 4 3593)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 4 3593 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 48 3548) (Block.part data10_4 0 4))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 48 3548 (by decide +kernel)) (Block.ok.part holds10_4 0 4 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 3537 59) (Block.add data10_2 (Block.part data10_3 0 48)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3537 59 (by decide +kernel)) (Block.ok.add holds10_2 (Block.ok.part holds10_3 0 48 (by decide +kernel))))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 3532 64) (Block.part data10_1 0 3537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3532 64 (by decide +kernel)) (Block.ok.part holds10_1 0 3537 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 3532)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 3532 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 2418 812) data9_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2418 812 (by decide +kernel)) holds9_4)

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 1617 1613) (Block.part data9_3 0 2418))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1617 1613 (by decide +kernel)) (Block.ok.part holds9_3 0 2418 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 763 2467) (Block.part data9_2 0 1617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 763 2467 (by decide +kernel)) (Block.ok.part holds9_2 0 1617 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 763 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 2137 1090) data8_3)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2137 1090 (by decide +kernel)) holds8_3)

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 1027 2201) (Block.part data8_2 0 2137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1027 2201 (by decide +kernel)) (Block.ok.part holds8_2 0 2137 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 1027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 1027 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 1551 1501) data7_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1551 1501 (by decide +kernel)) holds7_2)

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 1551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 1551 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_1 67 3020)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 67 3020 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 67))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 67 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 data5_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 holds5_1)

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := data3_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds3_0

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := data2_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds2_0

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := data1_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds1_0
