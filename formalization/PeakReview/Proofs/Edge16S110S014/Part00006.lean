module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S110S014.Data

/-! Terminal root 16. The kernel checks every transition on 163,433 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.part data13_0 1493 1096)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 1493 1096 (by decide +kernel))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 1493)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 1493 (by decide +kernel))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.part data12_1 2362 734)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 2362 734 (by decide +kernel))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.part data12_1 1054 1308)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 1054 1308 (by decide +kernel))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_0 2713 382) (Block.part data12_1 0 1054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 2713 382 (by decide +kernel)) (Block.ok.part holds12_1 0 1054 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.part data12_0 1176 1537)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 1176 1537 (by decide +kernel))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1176)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1176 (by decide +kernel))

theorem holds10_12 : Block.ok 16 data10_12 :=
  Block.pass (b := (Block.part data11_4 2932 917)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 2932 917 (by decide +kernel))

theorem holds10_11 : Block.ok 16 data10_11 :=
  Block.pass (b := (Block.part data11_4 2027 905)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 2027 905 (by decide +kernel))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.part data11_4 740 1287)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 740 1287 (by decide +kernel))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_3 3112 737) (Block.part data11_4 0 740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3112 737 (by decide +kernel)) (Block.ok.part holds11_4 0 740 (by decide +kernel)))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.part data11_3 1539 1573)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 1539 1573 (by decide +kernel))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_2 3704 145) (Block.part data11_3 0 1539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 3704 145 (by decide +kernel)) (Block.ok.part holds11_3 0 1539 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.part data11_2 2242 1462)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 2242 1462 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.part data11_2 566 1676)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 566 1676 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_1 2459 1390) (Block.part data11_2 0 566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2459 1390 (by decide +kernel)) (Block.ok.part holds11_2 0 566 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.part data11_1 510 1949)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 510 1949 (by decide +kernel))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_0 2579 1270) (Block.part data11_1 0 510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2579 1270 (by decide +kernel)) (Block.ok.part holds11_1 0 510 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1257 1322)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1257 1322 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1257)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1257 (by decide +kernel))

theorem holds9_29 : Block.ok 16 data9_29 :=
  Block.pass (b := (Block.part data10_12 2683 1307)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_12 2683 1307 (by decide +kernel))

theorem holds9_28 : Block.ok 16 data9_28 :=
  Block.pass (b := (Block.part data10_12 1343 1340)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_12 1343 1340 (by decide +kernel))

theorem holds9_27 : Block.ok 16 data9_27 :=
  Block.pass (b := (Block.add (Block.part data10_11 3902 88) (Block.part data10_12 0 1343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 3902 88 (by decide +kernel)) (Block.ok.part holds10_12 0 1343 (by decide +kernel)))

theorem holds9_26 : Block.ok 16 data9_26 :=
  Block.pass (b := (Block.part data10_11 2614 1288)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_11 2614 1288 (by decide +kernel))

theorem holds9_25 : Block.ok 16 data9_25 :=
  Block.pass (b := (Block.part data10_11 1350 1264)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_11 1350 1264 (by decide +kernel))

theorem holds9_24 : Block.ok 16 data9_24 :=
  Block.pass (b := (Block.add (Block.part data10_10 3857 133) (Block.part data10_11 0 1350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 3857 133 (by decide +kernel)) (Block.ok.part holds10_11 0 1350 (by decide +kernel)))

theorem holds9_23 : Block.ok 16 data9_23 :=
  Block.pass (b := (Block.part data10_10 2286 1571)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_10 2286 1571 (by decide +kernel))

theorem holds9_22 : Block.ok 16 data9_22 :=
  Block.pass (b := (Block.part data10_10 619 1667)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_10 619 1667 (by decide +kernel))

theorem holds9_21 : Block.ok 16 data9_21 :=
  Block.pass (b := (Block.add (Block.part data10_9 2995 995) (Block.part data10_10 0 619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 2995 995 (by decide +kernel)) (Block.ok.part holds10_10 0 619 (by decide +kernel)))

theorem holds9_20 : Block.ok 16 data9_20 :=
  Block.pass (b := (Block.part data10_9 1256 1739)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_9 1256 1739 (by decide +kernel))

theorem holds9_19 : Block.ok 16 data9_19 :=
  Block.pass (b := (Block.add (Block.part data10_8 3616 373) (Block.part data10_9 0 1256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 3616 373 (by decide +kernel)) (Block.ok.part holds10_9 0 1256 (by decide +kernel)))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.part data10_8 1797 1819)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_8 1797 1819 (by decide +kernel))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.add (Block.part data10_7 3872 118) (Block.part data10_8 0 1797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3872 118 (by decide +kernel)) (Block.ok.part holds10_8 0 1797 (by decide +kernel)))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.part data10_7 1929 1943)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 1929 1943 (by decide +kernel))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_6 3964 26) (Block.part data10_7 0 1929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3964 26 (by decide +kernel)) (Block.ok.part holds10_7 0 1929 (by decide +kernel)))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.part data10_6 2140 1824)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 2140 1824 (by decide +kernel))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.part data10_6 270 1870)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 270 1870 (by decide +kernel))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_5 2449 1541) (Block.part data10_6 0 270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 2449 1541 (by decide +kernel)) (Block.ok.part holds10_6 0 270 (by decide +kernel)))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.part data10_5 708 1741)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 708 1741 (by decide +kernel))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_4 2772 1217) (Block.part data10_5 0 708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2772 1217 (by decide +kernel)) (Block.ok.part holds10_5 0 708 (by decide +kernel)))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.part data10_4 725 2047)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 725 2047 (by decide +kernel))
