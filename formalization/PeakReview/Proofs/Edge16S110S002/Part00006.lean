module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S110S002.Data

/-! Terminal root 16. The kernel checks every transition on 161,984 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds14_0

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

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 844 887)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 844 887 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 844)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 844 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_1 1932 1258)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 1932 1258 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_1 729 1203)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 729 1203 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_0 2494 696) (Block.part data9_1 0 729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2494 696 (by decide +kernel)) (Block.ok.part holds9_1 0 729 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 1214 1280)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 1214 1280 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1214)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1214 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.part data8_4 831 2584)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_4 831 2584 (by decide +kernel))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_3 2181 1234) (Block.part data8_4 0 831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2181 1234 (by decide +kernel)) (Block.ok.part holds8_4 0 831 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_2 3414 1) (Block.part data8_3 0 2181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 3414 1 (by decide +kernel)) (Block.ok.part holds8_3 0 2181 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.part data8_2 1241 2173)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 1241 2173 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_1 2635 780) (Block.part data8_2 0 1241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2635 780 (by decide +kernel)) (Block.ok.part holds8_2 0 1241 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 583 2052)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 583 2052 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 1776 1638) (Block.part data8_1 0 583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 1776 1638 (by decide +kernel)) (Block.ok.part holds8_1 0 583 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1776)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1776 (by decide +kernel))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.part data7_7 865 3041)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_7 865 3041 (by decide +kernel))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_6 1931 1975) (Block.part data7_7 0 865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 1931 1975 (by decide +kernel)) (Block.ok.part holds7_7 0 865 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_5 3179 727) (Block.part data7_6 0 1931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3179 727 (by decide +kernel)) (Block.ok.part holds7_6 0 1931 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.part data7_5 416 2763)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_5 416 2763 (by decide +kernel))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_4 1509 2397) (Block.part data7_5 0 416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1509 2397 (by decide +kernel)) (Block.ok.part holds7_5 0 416 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_3 2644 1262) (Block.part data7_4 0 1509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 2644 1262 (by decide +kernel)) (Block.ok.part holds7_4 0 1509 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_2 3829 77) (Block.part data7_3 0 2644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3829 77 (by decide +kernel)) (Block.ok.part holds7_3 0 2644 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_2 1355 2474)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 1355 2474 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 3011 895) (Block.part data7_2 0 1355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3011 895 (by decide +kernel)) (Block.ok.part holds7_2 0 1355 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_1 809 2202)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 809 2202 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 2414 1492) (Block.part data7_1 0 809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2414 1492 (by decide +kernel)) (Block.ok.part holds7_1 0 809 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 2414)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 2414 (by decide +kernel))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.part data6_11 335 3582)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_11 335 3582 (by decide +kernel))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_10 713 3204) (Block.part data6_11 0 335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 713 3204 (by decide +kernel)) (Block.ok.part holds6_11 0 335 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_9 1099 2818) (Block.part data6_10 0 713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 1099 2818 (by decide +kernel)) (Block.ok.part holds6_10 0 713 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_8 1525 2392) (Block.part data6_9 0 1099))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 1525 2392 (by decide +kernel)) (Block.ok.part holds6_9 0 1099 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_7 1942 1975) (Block.part data6_8 0 1525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 1942 1975 (by decide +kernel)) (Block.ok.part holds6_8 0 1525 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_6 2374 1542) (Block.part data6_7 0 1942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2374 1542 (by decide +kernel)) (Block.ok.part holds6_7 0 1942 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_5 2809 1108) (Block.part data6_6 0 2374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2809 1108 (by decide +kernel)) (Block.ok.part holds6_6 0 2374 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_4 3405 512) (Block.part data6_5 0 2809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3405 512 (by decide +kernel)) (Block.ok.part holds6_5 0 2809 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_4 167 3238)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 167 3238 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_3 819 3098) (Block.part data6_4 0 167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 819 3098 (by decide +kernel)) (Block.ok.part holds6_4 0 167 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_2 1654 2263) (Block.part data6_3 0 819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1654 2263 (by decide +kernel)) (Block.ok.part holds6_3 0 819 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 2367 1550) (Block.part data6_2 0 1654))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2367 1550 (by decide +kernel)) (Block.ok.part holds6_2 0 1654 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 3012 904) (Block.part data6_1 0 2367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 3012 904 (by decide +kernel)) (Block.ok.part holds6_1 0 2367 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 3012)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 3012 (by decide +kernel))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_12 3733 147) data5_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 3733 147 (by decide +kernel)) holds5_13)
