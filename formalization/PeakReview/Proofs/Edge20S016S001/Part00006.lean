module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S016S001.Data

/-! Terminal root 20. The kernel checks every transition on 160,552 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := data16_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.part data12_0 1373 1113)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 1373 1113 (by decide +kernel))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1373)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1373 (by decide +kernel))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.part data11_1 346 1715)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 346 1715 (by decide +kernel))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 346))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 346 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.part data10_1 1445 1883)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1445 1883 (by decide +kernel))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 3189 138) (Block.part data10_1 0 1445))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3189 138 (by decide +kernel)) (Block.ok.part holds10_1 0 1445 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 3189)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 3189 (by decide +kernel))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.part data9_2 2250 1638)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 2250 1638 (by decide +kernel))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.part data9_2 569 1681)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 569 1681 (by decide +kernel))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 3248 640) (Block.part data9_2 0 569))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 3248 640 (by decide +kernel)) (Block.ok.part holds9_2 0 569 (by decide +kernel)))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.part data9_1 1625 1623)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 1625 1623 (by decide +kernel))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 3398 489) (Block.part data9_1 0 1625))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 3398 489 (by decide +kernel)) (Block.ok.part holds9_1 0 1625 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 3398)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 3398 (by decide +kernel))

theorem holds7_7 : Block.ok 20 data7_7 :=
  Block.pass (b := (Block.part data8_5 1150 2676)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_5 1150 2676 (by decide +kernel))

theorem holds7_6 : Block.ok 20 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_4 1888 1937) (Block.part data8_5 0 1150))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1888 1937 (by decide +kernel)) (Block.ok.part holds8_5 0 1150 (by decide +kernel)))

theorem holds7_5 : Block.ok 20 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_3 2885 940) (Block.part data8_4 0 1888))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2885 940 (by decide +kernel)) (Block.ok.part holds8_4 0 1888 (by decide +kernel)))

theorem holds7_4 : Block.ok 20 data7_4 :=
  Block.pass (b := (Block.part data8_3 667 2218)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 667 2218 (by decide +kernel))

theorem holds7_3 : Block.ok 20 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 1808 2017) (Block.part data8_3 0 667))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 1808 2017 (by decide +kernel)) (Block.ok.part holds8_3 0 667 (by decide +kernel)))

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 2853 972) (Block.part data8_2 0 1808))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2853 972 (by decide +kernel)) (Block.ok.part holds8_2 0 1808 (by decide +kernel)))

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.part data8_1 88 2765)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 88 2765 (by decide +kernel))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 88))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 88 (by decide +kernel)))

theorem holds6_9 : Block.ok 20 data6_9 :=
  Block.pass (b := (Block.part data7_7 1030 2731)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_7 1030 2731 (by decide +kernel))

theorem holds6_8 : Block.ok 20 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_6 1825 1936) (Block.part data7_7 0 1030))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 1825 1936 (by decide +kernel)) (Block.ok.part holds7_7 0 1030 (by decide +kernel)))

theorem holds6_7 : Block.ok 20 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_5 2068 1693) (Block.part data7_6 0 1825))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2068 1693 (by decide +kernel)) (Block.ok.part holds7_6 0 1825 (by decide +kernel)))

theorem holds6_6 : Block.ok 20 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_4 2565 1196) (Block.part data7_5 0 2068))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2565 1196 (by decide +kernel)) (Block.ok.part holds7_5 0 2068 (by decide +kernel)))

theorem holds6_5 : Block.ok 20 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_3 3632 129) (Block.part data7_4 0 2565))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3632 129 (by decide +kernel)) (Block.ok.part holds7_4 0 2565 (by decide +kernel)))

theorem holds6_4 : Block.ok 20 data6_4 :=
  Block.pass (b := (Block.part data7_3 674 2958)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 674 2958 (by decide +kernel))

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 1173 2588) (Block.part data7_3 0 674))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1173 2588 (by decide +kernel)) (Block.ok.part holds7_3 0 674 (by decide +kernel)))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 1921 1840) (Block.part data7_2 0 1173))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1921 1840 (by decide +kernel)) (Block.ok.part holds7_2 0 1173 (by decide +kernel)))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 2979 781) (Block.part data7_1 0 1921))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2979 781 (by decide +kernel)) (Block.ok.part holds7_1 0 1921 (by decide +kernel)))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 2979)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 2979 (by decide +kernel))

theorem holds5_10 : Block.ok 20 data5_10 :=
  Block.pass (b := (Block.part data6_9 282 3520)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_9 282 3520 (by decide +kernel))

theorem holds5_9 : Block.ok 20 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_8 692 3109) (Block.part data6_9 0 282))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 692 3109 (by decide +kernel)) (Block.ok.part holds6_9 0 282 (by decide +kernel)))

theorem holds5_8 : Block.ok 20 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_7 901 2901) (Block.part data6_8 0 692))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 901 2901 (by decide +kernel)) (Block.ok.part holds6_8 0 692 (by decide +kernel)))

theorem holds5_7 : Block.ok 20 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_6 822 2979) (Block.part data6_7 0 901))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 822 2979 (by decide +kernel)) (Block.ok.part holds6_7 0 901 (by decide +kernel)))

theorem holds5_6 : Block.ok 20 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_5 1320 2481) (Block.part data6_6 0 822))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 1320 2481 (by decide +kernel)) (Block.ok.part holds6_6 0 822 (by decide +kernel)))

theorem holds5_5 : Block.ok 20 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_4 2165 1637) (Block.part data6_5 0 1320))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2165 1637 (by decide +kernel)) (Block.ok.part holds6_5 0 1320 (by decide +kernel)))

theorem holds5_4 : Block.ok 20 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_3 2520 1281) (Block.part data6_4 0 2165))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2520 1281 (by decide +kernel)) (Block.ok.part holds6_4 0 2165 (by decide +kernel)))

theorem holds5_3 : Block.ok 20 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_2 2704 1098) (Block.part data6_3 0 2520))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2704 1098 (by decide +kernel)) (Block.ok.part holds6_3 0 2520 (by decide +kernel)))

theorem holds5_2 : Block.ok 20 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 3130 671) (Block.part data6_2 0 2704))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 3130 671 (by decide +kernel)) (Block.ok.part holds6_2 0 2704 (by decide +kernel)))

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 3561 240) (Block.part data6_1 0 3130))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 3561 240 (by decide +kernel)) (Block.ok.part holds6_1 0 3130 (by decide +kernel)))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 3561)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 3561 (by decide +kernel))
