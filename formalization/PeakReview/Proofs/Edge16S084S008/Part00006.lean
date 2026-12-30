module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S084S008.Data

/-! Terminal root 16. The kernel checks every transition on 165,011 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 188 201)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 188 201 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 188)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 188 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.part data8_1 2431 663)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 2431 663 (by decide +kernel))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.part data8_1 1705 726)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1705 726 (by decide +kernel))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.part data8_1 840 865)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 840 865 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.part data8_1 45 795)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 45 795 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_0 2424 669) (Block.part data8_1 0 45))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2424 669 (by decide +kernel)) (Block.ok.part holds8_1 0 45 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_0 1695 729)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1695 729 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 846 849)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 846 849 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 846)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 846 (by decide +kernel))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.part data7_7 2391 1621)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_7 2391 1621 (by decide +kernel))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.part data7_7 970 1421)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_7 970 1421 (by decide +kernel))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_6 3552 460) (Block.part data7_7 0 970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 3552 460 (by decide +kernel)) (Block.ok.part holds7_7 0 970 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.part data7_6 2103 1449)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_6 2103 1449 (by decide +kernel))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.part data7_6 669 1434)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_6 669 1434 (by decide +kernel))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_5 3113 899) (Block.part data7_6 0 669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3113 899 (by decide +kernel)) (Block.ok.part holds7_6 0 669 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.part data7_5 1525 1588)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_5 1525 1588 (by decide +kernel))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_4 3931 80) (Block.part data7_5 0 1525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3931 80 (by decide +kernel)) (Block.ok.part holds7_5 0 1525 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.part data7_4 2270 1661)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 2270 1661 (by decide +kernel))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.part data7_4 686 1584)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 686 1584 (by decide +kernel))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_3 3268 744) (Block.part data7_4 0 686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3268 744 (by decide +kernel)) (Block.ok.part holds7_4 0 686 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.part data7_3 1704 1564)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 1704 1564 (by decide +kernel))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.part data7_3 62 1642)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 62 1642 (by decide +kernel))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_2 2233 1779) (Block.part data7_3 0 62))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2233 1779 (by decide +kernel)) (Block.ok.part holds7_3 0 62 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_2 625 1608)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 625 1608 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_1 3000 1012) (Block.part data7_2 0 625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3000 1012 (by decide +kernel)) (Block.ok.part holds7_2 0 625 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_1 1317 1683)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1317 1683 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 3678 333) (Block.part data7_1 0 1317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3678 333 (by decide +kernel)) (Block.ok.part holds7_1 0 1317 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1882 1796)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1882 1796 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1882)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1882 (by decide +kernel))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.part data6_19 641 3319)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_19 641 3319 (by decide +kernel))

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_18 1163 2796) (Block.part data6_19 0 641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 1163 2796 (by decide +kernel)) (Block.ok.part holds6_19 0 641 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_17 1637 2323) (Block.part data6_18 0 1163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 1637 2323 (by decide +kernel)) (Block.ok.part holds6_18 0 1163 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_16 2384 1575) (Block.part data6_17 0 1637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 2384 1575 (by decide +kernel)) (Block.ok.part holds6_17 0 1637 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_15 3058 902) (Block.part data6_16 0 2384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 3058 902 (by decide +kernel)) (Block.ok.part holds6_16 0 2384 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_14 3770 189) (Block.part data6_15 0 3058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 3770 189 (by decide +kernel)) (Block.ok.part holds6_15 0 3058 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.part data6_14 367 3403)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_14 367 3403 (by decide +kernel))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_13 842 3118) (Block.part data6_14 0 367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 842 3118 (by decide +kernel)) (Block.ok.part holds6_14 0 367 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_12 1338 2621) (Block.part data6_13 0 842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 1338 2621 (by decide +kernel)) (Block.ok.part holds6_13 0 842 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_11 1922 2038) (Block.part data6_12 0 1338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 1922 2038 (by decide +kernel)) (Block.ok.part holds6_12 0 1338 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_10 2584 1375) (Block.part data6_11 0 1922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 2584 1375 (by decide +kernel)) (Block.ok.part holds6_11 0 1922 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_9 3386 574) (Block.part data6_10 0 2584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 3386 574 (by decide +kernel)) (Block.ok.part holds6_10 0 2584 (by decide +kernel)))
