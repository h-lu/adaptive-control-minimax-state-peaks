module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S101S005.Data

/-! Terminal root 16. The kernel checks every transition on 162,956 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := data16_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.part data13_0 1753 1481)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 1753 1481 (by decide +kernel))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.part data13_0 904 849)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 904 849 (by decide +kernel))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 904)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 904 (by decide +kernel))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.part data12_2 1043 2395)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_2 1043 2395 (by decide +kernel))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_1 2762 676) (Block.part data12_2 0 1043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 2762 676 (by decide +kernel)) (Block.ok.part holds12_2 0 1043 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.part data12_1 1425 1337)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 1425 1337 (by decide +kernel))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_1 85 1340)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 85 1340 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 1830 1607) (Block.part data12_1 0 85))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 1830 1607 (by decide +kernel)) (Block.ok.part holds12_1 0 85 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1830)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1830 (by decide +kernel))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.part data11_5 980 2845)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_5 980 2845 (by decide +kernel))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_4 2300 1525) (Block.part data11_5 0 980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 2300 1525 (by decide +kernel)) (Block.ok.part holds11_5 0 980 (by decide +kernel)))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.part data11_4 289 2011)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 289 2011 (by decide +kernel))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_3 2302 1523) (Block.part data11_4 0 289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 2302 1523 (by decide +kernel)) (Block.ok.part holds11_4 0 289 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.part data11_3 455 1847)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 455 1847 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_2 2360 1465) (Block.part data11_3 0 455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 2360 1465 (by decide +kernel)) (Block.ok.part holds11_3 0 455 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_2 467 1893)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 467 1893 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 2522 1303) (Block.part data11_2 0 467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2522 1303 (by decide +kernel)) (Block.ok.part holds11_2 0 467 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 575 1947)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 575 1947 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 2182 1642) (Block.part data11_1 0 575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2182 1642 (by decide +kernel)) (Block.ok.part holds11_1 0 575 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 2182)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 2182 (by decide +kernel))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.part data10_10 890 3060)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_10 890 3060 (by decide +kernel))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_9 2000 1950) (Block.part data10_10 0 890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 2000 1950 (by decide +kernel)) (Block.ok.part holds10_10 0 890 (by decide +kernel)))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_8 3245 705) (Block.part data10_9 0 2000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 3245 705 (by decide +kernel)) (Block.ok.part holds10_9 0 2000 (by decide +kernel)))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.part data10_8 786 2459)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_8 786 2459 (by decide +kernel))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_7 2265 1685) (Block.part data10_8 0 786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 2265 1685 (by decide +kernel)) (Block.ok.part holds10_8 0 786 (by decide +kernel)))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_6 3939 11) (Block.part data10_7 0 2265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3939 11 (by decide +kernel)) (Block.ok.part holds10_7 0 2265 (by decide +kernel)))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.part data10_6 1643 2296)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 1643 2296 (by decide +kernel))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_5 3343 607) (Block.part data10_6 0 1643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 3343 607 (by decide +kernel)) (Block.ok.part holds10_6 0 1643 (by decide +kernel)))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.part data10_5 1083 2260)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 1083 2260 (by decide +kernel))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_4 2770 1180) (Block.part data10_5 0 1083))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2770 1180 (by decide +kernel)) (Block.ok.part holds10_5 0 1083 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.part data10_4 513 2257)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 513 2257 (by decide +kernel))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_3 2261 1689) (Block.part data10_4 0 513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 2261 1689 (by decide +kernel)) (Block.ok.part holds10_4 0 513 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.part data10_3 123 2138)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 123 2138 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_2 1780 2170) (Block.part data10_3 0 123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 1780 2170 (by decide +kernel)) (Block.ok.part holds10_3 0 123 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_1 3359 591) (Block.part data10_2 0 1780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3359 591 (by decide +kernel)) (Block.ok.part holds10_2 0 1780 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.part data10_1 917 2442)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 917 2442 (by decide +kernel))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 2456 1494) (Block.part data10_1 0 917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2456 1494 (by decide +kernel)) (Block.ok.part holds10_1 0 917 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2456)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2456 (by decide +kernel))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.part data9_17 690 3190)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_17 690 3190 (by decide +kernel))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_16 1368 2511) (Block.part data9_17 0 690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 1368 2511 (by decide +kernel)) (Block.ok.part holds9_17 0 690 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_15 2344 1535) (Block.part data9_16 0 1368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 2344 1535 (by decide +kernel)) (Block.ok.part holds9_16 0 1368 (by decide +kernel)))
