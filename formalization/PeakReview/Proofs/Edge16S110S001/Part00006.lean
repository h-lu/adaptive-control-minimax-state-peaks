module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S110S001.Data

/-! Terminal root 16. The kernel checks every transition on 159,963 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds13_0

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
  Block.pass (b := (Block.part data9_0 1246 1071)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 1246 1071 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1246)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1246 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.part data8_1 1948 1759)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1948 1759 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_1 353 1595)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 353 1595 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_0 2599 1107) (Block.part data8_1 0 353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2599 1107 (by decide +kernel)) (Block.ok.part holds8_1 0 353 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 1319 1280)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1319 1280 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1319)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1319 (by decide +kernel))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.part data7_4 1761 2201)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 1761 2201 (by decide +kernel))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_3 3456 506) (Block.part data7_4 0 1761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3456 506 (by decide +kernel)) (Block.ok.part holds7_4 0 1761 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.part data7_3 1361 2095)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 1361 2095 (by decide +kernel))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_2 3210 752) (Block.part data7_3 0 1361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3210 752 (by decide +kernel)) (Block.ok.part holds7_3 0 1361 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_2 1236 1974)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 1236 1974 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_1 3400 562) (Block.part data7_2 0 1236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3400 562 (by decide +kernel)) (Block.ok.part holds7_2 0 1236 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_1 1484 1916)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1484 1916 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 3591 370) (Block.part data7_1 0 1484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3591 370 (by decide +kernel)) (Block.ok.part holds7_1 0 1484 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1672 1919)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1672 1919 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1672)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1672 (by decide +kernel))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.part data6_9 474 3219)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_9 474 3219 (by decide +kernel))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_8 1101 2592) (Block.part data6_9 0 474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 1101 2592 (by decide +kernel)) (Block.ok.part holds6_9 0 474 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_7 1731 1962) (Block.part data6_8 0 1101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 1731 1962 (by decide +kernel)) (Block.ok.part holds6_8 0 1101 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_6 2428 1265) (Block.part data6_7 0 1731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2428 1265 (by decide +kernel)) (Block.ok.part holds6_7 0 1731 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_5 2994 698) (Block.part data6_6 0 2428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2994 698 (by decide +kernel)) (Block.ok.part holds6_6 0 2428 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_4 3560 133) (Block.part data6_5 0 2994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3560 133 (by decide +kernel)) (Block.ok.part holds6_5 0 2994 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_4 384 3176)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 384 3176 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_3 787 2906) (Block.part data6_4 0 384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 787 2906 (by decide +kernel)) (Block.ok.part holds6_4 0 384 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_2 1451 2242) (Block.part data6_3 0 787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1451 2242 (by decide +kernel)) (Block.ok.part holds6_3 0 787 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 2191 1502) (Block.part data6_2 0 1451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2191 1502 (by decide +kernel)) (Block.ok.part holds6_2 0 1451 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2957 735) (Block.part data6_1 0 2191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2957 735 (by decide +kernel)) (Block.ok.part holds6_1 0 2191 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2957)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2957 (by decide +kernel))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_10 3727 136) data5_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 3727 136 (by decide +kernel)) holds5_11)

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_9 3606 257) (Block.part data5_10 0 3727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 3606 257 (by decide +kernel)) (Block.ok.part holds5_10 0 3727 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_8 3625 238) (Block.part data5_9 0 3606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 3625 238 (by decide +kernel)) (Block.ok.part holds5_9 0 3606 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_7 3668 195) (Block.part data5_8 0 3625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 3668 195 (by decide +kernel)) (Block.ok.part holds5_8 0 3625 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_6 3728 135) (Block.part data5_7 0 3668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 3728 135 (by decide +kernel)) (Block.ok.part holds5_7 0 3668 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_5 3802 62) (Block.part data5_6 0 3728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3802 62 (by decide +kernel)) (Block.ok.part holds5_6 0 3728 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_5 14 3788)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_5 14 3788 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 14 3849) (Block.part data5_5 0 14))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 14 3849 (by decide +kernel)) (Block.ok.part holds5_5 0 14 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 14 3849) (Block.part data5_4 0 14))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 14 3849 (by decide +kernel)) (Block.ok.part holds5_4 0 14 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 186 3677) (Block.part data5_3 0 14))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 186 3677 (by decide +kernel)) (Block.ok.part holds5_3 0 14 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 148 3715) (Block.part data5_2 0 186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 148 3715 (by decide +kernel)) (Block.ok.part holds5_2 0 186 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 148 (by decide +kernel)))
