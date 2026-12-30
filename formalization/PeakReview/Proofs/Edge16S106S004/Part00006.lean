module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S106S004.Data

/-! Terminal root 16. The kernel checks every transition on 163,445 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106S004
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

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_0 2412 1523)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 2412 1523 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 1361 1051)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1361 1051 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1361)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1361 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_2 1333 2135)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 1333 2135 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_1 3139 329) (Block.part data5_2 0 1333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3139 329 (by decide +kernel)) (Block.ok.part holds5_2 0 1333 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_1 1464 1675)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1464 1675 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_0 3351 117) (Block.part data5_1 0 1464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3351 117 (by decide +kernel)) (Block.ok.part holds5_1 0 1464 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 1531 1820)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1531 1820 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1531)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1531 (by decide +kernel))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.part data4_5 1249 2326)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_5 1249 2326 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_4 2416 1158) (Block.part data4_5 0 1249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2416 1158 (by decide +kernel)) (Block.ok.part holds4_5 0 1249 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_3 3557 17) (Block.part data4_4 0 2416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3557 17 (by decide +kernel)) (Block.ok.part holds4_4 0 2416 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_3 953 2604)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 953 2604 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_2 1994 1580) (Block.part data4_3 0 953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1994 1580 (by decide +kernel)) (Block.ok.part holds4_3 0 953 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_1 3167 407) (Block.part data4_2 0 1994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3167 407 (by decide +kernel)) (Block.ok.part holds4_2 0 1994 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_1 793 2374)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 793 2374 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2088 1486) (Block.part data4_1 0 793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2088 1486 (by decide +kernel)) (Block.ok.part holds4_1 0 793 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2088)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2088 (by decide +kernel))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.part data3_8 1103 2819)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_8 1103 2819 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_7 2054 1868) (Block.part data3_8 0 1103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 2054 1868 (by decide +kernel)) (Block.ok.part holds3_8 0 1103 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_6 3199 722) (Block.part data3_7 0 2054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 3199 722 (by decide +kernel)) (Block.ok.part holds3_7 0 2054 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.part data3_6 150 3049)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_6 150 3049 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_5 1131 2791) (Block.part data3_6 0 150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1131 2791 (by decide +kernel)) (Block.ok.part holds3_6 0 150 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_4 2015 1907) (Block.part data3_5 0 1131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2015 1907 (by decide +kernel)) (Block.ok.part holds3_5 0 1131 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_3 3059 862) (Block.part data3_4 0 2015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3059 862 (by decide +kernel)) (Block.ok.part holds3_4 0 2015 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_3 102 2957)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 102 2957 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 1003 2919) (Block.part data3_3 0 102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1003 2919 (by decide +kernel)) (Block.ok.part holds3_3 0 102 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 1862 2060) (Block.part data3_2 0 1003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1862 2060 (by decide +kernel)) (Block.ok.part holds3_2 0 1003 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2798 1123) (Block.part data3_1 0 1862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2798 1123 (by decide +kernel)) (Block.ok.part holds3_1 0 1862 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2798)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2798 (by decide +kernel))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.part data2_11 159 3784)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_11 159 3784 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_10 457 3486) (Block.part data2_11 0 159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 457 3486 (by decide +kernel)) (Block.ok.part holds2_11 0 159 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 1022 2921) (Block.part data2_10 0 457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 1022 2921 (by decide +kernel)) (Block.ok.part holds2_10 0 457 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 1609 2334) (Block.part data2_9 0 1022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 1609 2334 (by decide +kernel)) (Block.ok.part holds2_9 0 1022 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 2102 1841) (Block.part data2_8 0 1609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 2102 1841 (by decide +kernel)) (Block.ok.part holds2_8 0 1609 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 2474 1469) (Block.part data2_7 0 2102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 2474 1469 (by decide +kernel)) (Block.ok.part holds2_7 0 2102 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 2729 1214) (Block.part data2_6 0 2474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2729 1214 (by decide +kernel)) (Block.ok.part holds2_6 0 2474 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 3211 732) (Block.part data2_5 0 2729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 3211 732 (by decide +kernel)) (Block.ok.part holds2_5 0 2729 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 3437 506) (Block.part data2_4 0 3211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3437 506 (by decide +kernel)) (Block.ok.part holds2_4 0 3211 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 3478 465) (Block.part data2_3 0 3437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 3478 465 (by decide +kernel)) (Block.ok.part holds2_3 0 3437 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 3745 198) (Block.part data2_2 0 3478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3745 198 (by decide +kernel)) (Block.ok.part holds2_2 0 3478 (by decide +kernel)))
