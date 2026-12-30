module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S089S003.Data

/-! Terminal root 16. The kernel checks every transition on 159,594 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089S003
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

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1236 2702)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1236 2702 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1236)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1236 (by decide +kernel))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_1 2142 1793)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 2142 1793 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_1 437 1705)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 437 1705 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_0 2990 944) (Block.part data6_1 0 437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2990 944 (by decide +kernel)) (Block.ok.part holds6_1 0 437 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_0 1774 1216)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1774 1216 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 677 1097)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 677 1097 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 677)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 677 (by decide +kernel))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.part data5_5 1167 2227)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_5 1167 2227 (by decide +kernel))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_4 2278 1115) (Block.part data5_5 0 1167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2278 1115 (by decide +kernel)) (Block.ok.part holds5_5 0 1167 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.part data5_4 124 2154)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 124 2154 (by decide +kernel))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_3 1424 1969) (Block.part data5_4 0 124))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1424 1969 (by decide +kernel)) (Block.ok.part holds5_4 0 124 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_2 3032 361) (Block.part data5_3 0 1424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3032 361 (by decide +kernel)) (Block.ok.part holds5_3 0 1424 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_2 1476 1556)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 1476 1556 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_1 3306 87) (Block.part data5_2 0 1476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3306 87 (by decide +kernel)) (Block.ok.part holds5_2 0 1476 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_1 1606 1700)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1606 1700 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_1 53 1553)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 53 1553 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 1806 1587) (Block.part data5_1 0 53))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 1806 1587 (by decide +kernel)) (Block.ok.part holds5_1 0 53 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1806)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1806 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.part data4_10 327 3631)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_10 327 3631 (by decide +kernel))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_9 828 3130) (Block.part data4_10 0 327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 828 3130 (by decide +kernel)) (Block.ok.part holds4_10 0 327 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_8 1507 2451) (Block.part data4_9 0 828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 1507 2451 (by decide +kernel)) (Block.ok.part holds4_9 0 828 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_7 2273 1685) (Block.part data4_8 0 1507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2273 1685 (by decide +kernel)) (Block.ok.part holds4_8 0 1507 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_6 3190 768) (Block.part data4_7 0 2273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 3190 768 (by decide +kernel)) (Block.ok.part holds4_7 0 2273 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.part data4_6 118 3072)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_6 118 3072 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_5 1067 2891) (Block.part data4_6 0 118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 1067 2891 (by decide +kernel)) (Block.ok.part holds4_6 0 118 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_4 1934 2024) (Block.part data4_5 0 1067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 1934 2024 (by decide +kernel)) (Block.ok.part holds4_5 0 1067 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_3 2705 1253) (Block.part data4_4 0 1934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2705 1253 (by decide +kernel)) (Block.ok.part holds4_4 0 1934 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_2 3608 350) (Block.part data4_3 0 2705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3608 350 (by decide +kernel)) (Block.ok.part holds4_3 0 2705 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_2 720 2888)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 720 2888 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 1891 2067) (Block.part data4_2 0 720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1891 2067 (by decide +kernel)) (Block.ok.part holds4_2 0 720 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3044 913) (Block.part data4_1 0 1891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3044 913 (by decide +kernel)) (Block.ok.part holds4_1 0 1891 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3044)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3044 (by decide +kernel))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_12 3534 356) data3_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 3534 356 (by decide +kernel)) holds3_13)

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_11 3218 671) (Block.part data3_12 0 3534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 3218 671 (by decide +kernel)) (Block.ok.part holds3_12 0 3534 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_10 2874 1016) (Block.part data3_11 0 3218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 2874 1016 (by decide +kernel)) (Block.ok.part holds3_11 0 3218 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_9 2574 1315) (Block.part data3_10 0 2874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 2574 1315 (by decide +kernel)) (Block.ok.part holds3_10 0 2874 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_8 2420 1470) (Block.part data3_9 0 2574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 2420 1470 (by decide +kernel)) (Block.ok.part holds3_9 0 2574 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_7 2481 1408) (Block.part data3_8 0 2420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 2481 1408 (by decide +kernel)) (Block.ok.part holds3_8 0 2420 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 2522 1368) (Block.part data3_7 0 2481))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2522 1368 (by decide +kernel)) (Block.ok.part holds3_7 0 2481 (by decide +kernel)))
