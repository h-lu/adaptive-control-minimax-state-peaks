module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S102S004.Data

/-! Terminal root 16. The kernel checks every transition on 163,753 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 917 1070)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 917 1070 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 917)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 917 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_1 1481 1135)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1481 1135 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_1 49 1432)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 49 1432 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 1232 1383) (Block.part data5_1 0 49))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 1232 1383 (by decide +kernel)) (Block.ok.part holds5_1 0 49 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1232)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1232 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.part data4_3 1825 1715)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 1825 1715 (by decide +kernel))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_2 3530 10) (Block.part data4_3 0 1825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3530 10 (by decide +kernel)) (Block.ok.part holds4_3 0 1825 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_2 1665 1865)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 1665 1865 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_1 3161 379) (Block.part data4_2 0 1665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3161 379 (by decide +kernel)) (Block.ok.part holds4_2 0 1665 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_1 1505 1656)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1505 1656 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_0 3383 157) (Block.part data4_1 0 1505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3383 157 (by decide +kernel)) (Block.ok.part holds4_1 0 1505 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 1712 1671)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1712 1671 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1712)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1712 (by decide +kernel))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.part data3_7 1404 2479)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_7 1404 2479 (by decide +kernel))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_6 2806 1076) (Block.part data3_7 0 1404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2806 1076 (by decide +kernel)) (Block.ok.part holds3_7 0 1404 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.part data3_6 405 2401)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_6 405 2401 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_5 1836 2046) (Block.part data3_6 0 405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1836 2046 (by decide +kernel)) (Block.ok.part holds3_6 0 405 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_4 3285 597) (Block.part data3_5 0 1836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3285 597 (by decide +kernel)) (Block.ok.part holds3_5 0 1836 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.part data3_4 863 2422)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 863 2422 (by decide +kernel))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_3 2270 1613) (Block.part data3_4 0 863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2270 1613 (by decide +kernel)) (Block.ok.part holds3_4 0 863 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_2 3694 188) (Block.part data3_3 0 2270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 3694 188 (by decide +kernel)) (Block.ok.part holds3_3 0 2270 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_2 1170 2524)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 1170 2524 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 2780 1102) (Block.part data3_2 0 1170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2780 1102 (by decide +kernel)) (Block.ok.part holds3_2 0 1170 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_1 587 2193)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 587 2193 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2334 1548) (Block.part data3_1 0 587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2334 1548 (by decide +kernel)) (Block.ok.part holds3_1 0 587 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2334)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2334 (by decide +kernel))

theorem holds1_14 : Block.ok 16 data1_14 :=
  Block.pass (b := (Block.part data2_12 430 3431)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_12 430 3431 (by decide +kernel))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_11 694 3167) (Block.part data2_12 0 430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 694 3167 (by decide +kernel)) (Block.ok.part holds2_12 0 430 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_10 1166 2695) (Block.part data2_11 0 694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 1166 2695 (by decide +kernel)) (Block.ok.part holds2_11 0 694 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_9 1611 2250) (Block.part data2_10 0 1166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 1611 2250 (by decide +kernel)) (Block.ok.part holds2_10 0 1166 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_8 1982 1879) (Block.part data2_9 0 1611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 1982 1879 (by decide +kernel)) (Block.ok.part holds2_9 0 1611 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_7 2050 1811) (Block.part data2_8 0 1982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 2050 1811 (by decide +kernel)) (Block.ok.part holds2_8 0 1982 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_6 2570 1290) (Block.part data2_7 0 2050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 2570 1290 (by decide +kernel)) (Block.ok.part holds2_7 0 2050 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_5 3218 643) (Block.part data2_6 0 2570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 3218 643 (by decide +kernel)) (Block.ok.part holds2_6 0 2570 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_4 3749 112) (Block.part data2_5 0 3218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 3749 112 (by decide +kernel)) (Block.ok.part holds2_5 0 3218 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_4 448 3301)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_4 448 3301 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 1111 2750) (Block.part data2_4 0 448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1111 2750 (by decide +kernel)) (Block.ok.part holds2_4 0 448 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 1945 1916) (Block.part data2_3 0 1111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1945 1916 (by decide +kernel)) (Block.ok.part holds2_3 0 1111 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2557 1304) (Block.part data2_2 0 1945))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2557 1304 (by decide +kernel)) (Block.ok.part holds2_2 0 1945 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3155 705) (Block.part data2_1 0 2557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3155 705 (by decide +kernel)) (Block.ok.part holds2_1 0 2557 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3155)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3155 (by decide +kernel))
