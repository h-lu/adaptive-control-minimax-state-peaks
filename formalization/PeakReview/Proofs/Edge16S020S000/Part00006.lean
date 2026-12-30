module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S020S000.Data

/-! Terminal root 16. The kernel checks every transition on 160,318 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_0 2741 1132)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 2741 1132 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_0 1475 1266)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1475 1266 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 618 857)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 618 857 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 618)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 618 (by decide +kernel))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.part data7_3 1650 1496)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 1650 1496 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_2 2403 743) (Block.part data7_3 0 1650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2403 743 (by decide +kernel)) (Block.ok.part holds7_3 0 1650 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_1 3017 129) (Block.part data7_2 0 2403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3017 129 (by decide +kernel)) (Block.ok.part holds7_2 0 2403 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_1 1036 1981)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1036 1981 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 2824 322) (Block.part data7_1 0 1036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2824 322 (by decide +kernel)) (Block.ok.part holds7_1 0 1036 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1493 1331)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1493 1331 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1493)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1493 (by decide +kernel))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.part data6_6 1924 1917)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_6 1924 1917 (by decide +kernel))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_5 3571 269) (Block.part data6_6 0 1924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 3571 269 (by decide +kernel)) (Block.ok.part holds6_6 0 1924 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.part data6_5 810 2761)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 810 2761 (by decide +kernel))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_4 1469 2372) (Block.part data6_5 0 810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 1469 2372 (by decide +kernel)) (Block.ok.part holds6_5 0 810 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_3 2325 1515) (Block.part data6_4 0 1469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2325 1515 (by decide +kernel)) (Block.ok.part holds6_4 0 1469 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_2 3442 399) (Block.part data6_3 0 2325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 3442 399 (by decide +kernel)) (Block.ok.part holds6_3 0 2325 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_2 988 2454)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 988 2454 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_1 2781 1059) (Block.part data6_2 0 988))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2781 1059 (by decide +kernel)) (Block.ok.part holds6_2 0 988 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 614 2167)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 614 2167 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2212 1628) (Block.part data6_1 0 614))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2212 1628 (by decide +kernel)) (Block.ok.part holds6_1 0 614 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2212)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2212 (by decide +kernel))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.part data5_10 965 3006)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_10 965 3006 (by decide +kernel))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_9 1804 2167) (Block.part data5_10 0 965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 1804 2167 (by decide +kernel)) (Block.ok.part holds5_10 0 965 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_8 2620 1351) (Block.part data5_9 0 1804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 2620 1351 (by decide +kernel)) (Block.ok.part holds5_9 0 1804 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_7 3282 689) (Block.part data5_8 0 2620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 3282 689 (by decide +kernel)) (Block.ok.part holds5_8 0 2620 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_6 3901 70) (Block.part data5_7 0 3282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 3901 70 (by decide +kernel)) (Block.ok.part holds5_7 0 3282 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.part data5_6 574 3327)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_6 574 3327 (by decide +kernel))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_5 1070 2901) (Block.part data5_6 0 574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 1070 2901 (by decide +kernel)) (Block.ok.part holds5_6 0 574 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_4 1721 2250) (Block.part data5_5 0 1070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 1721 2250 (by decide +kernel)) (Block.ok.part holds5_5 0 1070 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_3 2718 1253) (Block.part data5_4 0 1721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2718 1253 (by decide +kernel)) (Block.ok.part holds5_4 0 1721 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_2 3720 251) (Block.part data5_3 0 2718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3720 251 (by decide +kernel)) (Block.ok.part holds5_3 0 2718 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_2 716 3004)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 716 3004 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 1747 2224) (Block.part data5_2 0 716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1747 2224 (by decide +kernel)) (Block.ok.part holds5_2 0 716 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2896 1074) (Block.part data5_1 0 1747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2896 1074 (by decide +kernel)) (Block.ok.part holds5_1 0 1747 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2896)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2896 (by decide +kernel))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.part data4_13 140 3617)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_13 140 3617 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_12 187 3570) (Block.part data4_13 0 140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 187 3570 (by decide +kernel)) (Block.ok.part holds4_13 0 140 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_11 94 3663) (Block.part data4_12 0 187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 94 3663 (by decide +kernel)) (Block.ok.part holds4_12 0 187 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_10 165 3591) (Block.part data4_11 0 94))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 165 3591 (by decide +kernel)) (Block.ok.part holds4_11 0 94 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_9 131 3626) (Block.part data4_10 0 165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 131 3626 (by decide +kernel)) (Block.ok.part holds4_10 0 165 (by decide +kernel)))
