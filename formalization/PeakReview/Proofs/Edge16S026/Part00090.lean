module

public import PeakReview.Proofs.Edge16S026.Part00083

/-! Terminal root 16. The kernel checks every transition on 165,500 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 2788 1225) (Block.add data16_14 (Block.part data16_15 0 618)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 2788 1225 (by decide +kernel)) (Block.ok.add holds16_14 (Block.ok.part holds16_15 0 618 (by decide +kernel))))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 1190 2822) (Block.part data16_13 0 2788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 1190 2822 (by decide +kernel)) (Block.ok.part holds16_13 0 2788 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 3624 388) (Block.add data16_11 (Block.part data16_12 0 1190)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 3624 388 (by decide +kernel)) (Block.ok.add holds16_11 (Block.ok.part holds16_12 0 1190 (by decide +kernel))))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 2147 1866) (Block.part data16_10 0 3624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 2147 1866 (by decide +kernel)) (Block.ok.part holds16_10 0 3624 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 635 3377) (Block.part data16_9 0 2147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 635 3377 (by decide +kernel)) (Block.ok.part holds16_9 0 2147 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 3163 849) (Block.add data16_7 (Block.part data16_8 0 635)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 3163 849 (by decide +kernel)) (Block.ok.add holds16_7 (Block.ok.part holds16_8 0 635 (by decide +kernel))))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 1641 2372) (Block.part data16_6 0 3163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 1641 2372 (by decide +kernel)) (Block.ok.part holds16_6 0 3163 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 67 3945) (Block.part data16_5 0 1641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 67 3945 (by decide +kernel)) (Block.ok.part holds16_5 0 1641 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2755 1257) (Block.add data16_3 (Block.part data16_4 0 67)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2755 1257 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 67 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1442 2571) (Block.part data16_2 0 2755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1442 2571 (by decide +kernel)) (Block.ok.part holds16_2 0 2755 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1442 (by decide +kernel)))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_19 2424 1586) data15_20)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 2424 1586 (by decide +kernel)) holds15_20)

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_18 775 3236) (Block.part data15_19 0 2424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 775 3236 (by decide +kernel)) (Block.ok.part holds15_19 0 2424 (by decide +kernel)))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_16 3112 898) (Block.add data15_17 (Block.part data15_18 0 775)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 3112 898 (by decide +kernel)) (Block.ok.add holds15_17 (Block.ok.part holds15_18 0 775 (by decide +kernel))))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_15 1323 2688) (Block.part data15_16 0 3112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 1323 2688 (by decide +kernel)) (Block.ok.part holds15_16 0 3112 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_13 3582 429) (Block.add data15_14 (Block.part data15_15 0 1323)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 3582 429 (by decide +kernel)) (Block.ok.add holds15_14 (Block.ok.part holds15_15 0 1323 (by decide +kernel))))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_12 1852 2158) (Block.part data15_13 0 3582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 1852 2158 (by decide +kernel)) (Block.ok.part holds15_13 0 3582 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_11 189 3821) (Block.part data15_12 0 1852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 189 3821 (by decide +kernel)) (Block.ok.part holds15_12 0 1852 (by decide +kernel)))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 2603 1407) (Block.add data15_10 (Block.part data15_11 0 189)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 2603 1407 (by decide +kernel)) (Block.ok.add holds15_10 (Block.ok.part holds15_11 0 189 (by decide +kernel))))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 1021 2989) (Block.part data15_9 0 2603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 1021 2989 (by decide +kernel)) (Block.ok.part holds15_9 0 2603 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 3537 473) (Block.add data15_7 (Block.part data15_8 0 1021)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 3537 473 (by decide +kernel)) (Block.ok.add holds15_7 (Block.ok.part holds15_8 0 1021 (by decide +kernel))))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 2125 1886) (Block.part data15_6 0 3537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 2125 1886 (by decide +kernel)) (Block.ok.part holds15_6 0 3537 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 554 3456) (Block.part data15_5 0 2125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 554 3456 (by decide +kernel)) (Block.ok.part holds15_5 0 2125 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 3012 999) (Block.add data15_3 (Block.part data15_4 0 554)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 3012 999 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 554 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1537 2473) (Block.part data15_2 0 3012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1537 2473 (by decide +kernel)) (Block.ok.part holds15_2 0 3012 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1537 (by decide +kernel)))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_13 2589 1347) data14_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 2589 1347 (by decide +kernel)) holds14_14)

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_12 1216 2720) (Block.part data14_13 0 2589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 1216 2720 (by decide +kernel)) (Block.ok.part holds14_13 0 2589 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 3711 224) (Block.add data14_11 (Block.part data14_12 0 1216)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 3711 224 (by decide +kernel)) (Block.ok.add holds14_11 (Block.ok.part holds14_12 0 1216 (by decide +kernel))))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 2215 1721) (Block.part data14_10 0 3711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 2215 1721 (by decide +kernel)) (Block.ok.part holds14_10 0 3711 (by decide +kernel)))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_8 782 3154) (Block.part data14_9 0 2215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 782 3154 (by decide +kernel)) (Block.ok.part holds14_9 0 2215 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 3338 598) (Block.add data14_7 (Block.part data14_8 0 782)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 3338 598 (by decide +kernel)) (Block.ok.add holds14_7 (Block.ok.part holds14_8 0 782 (by decide +kernel))))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 1833 2102) (Block.part data14_6 0 3338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 1833 2102 (by decide +kernel)) (Block.ok.part holds14_6 0 3338 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_4 367 3569) (Block.part data14_5 0 1833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 367 3569 (by decide +kernel)) (Block.ok.part holds14_5 0 1833 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2926 1010) (Block.add data14_3 (Block.part data14_4 0 367)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2926 1010 (by decide +kernel)) (Block.ok.add holds14_3 (Block.ok.part holds14_4 0 367 (by decide +kernel))))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1485 2451) (Block.part data14_2 0 2926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1485 2451 (by decide +kernel)) (Block.ok.part holds14_2 0 2926 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1485 (by decide +kernel)))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_9 3266 644) data13_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 3266 644 (by decide +kernel)) holds13_10)

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 2510 1400) (Block.part data13_9 0 3266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 2510 1400 (by decide +kernel)) (Block.ok.part holds13_9 0 3266 (by decide +kernel)))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 1749 2161) (Block.part data13_8 0 2510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 1749 2161 (by decide +kernel)) (Block.ok.part holds13_8 0 2510 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_6 804 3106) (Block.part data13_7 0 1749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 804 3106 (by decide +kernel)) (Block.ok.part holds13_7 0 1749 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 3843 67) (Block.add data13_5 (Block.part data13_6 0 804)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 3843 67 (by decide +kernel)) (Block.ok.add holds13_5 (Block.ok.part holds13_6 0 804 (by decide +kernel))))
