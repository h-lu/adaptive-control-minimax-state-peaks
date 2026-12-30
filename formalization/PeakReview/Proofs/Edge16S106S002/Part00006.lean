module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S106S002.Data

/-! Terminal root 16. The kernel checks every transition on 156,579 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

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
  Block.pass (b := (Block.part data7_0 749 1216)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 749 1216 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 749)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 749 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 384 2127)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 384 2127 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 1158 1352) (Block.part data6_1 0 384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 1158 1352 (by decide +kernel)) (Block.ok.part holds6_1 0 384 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1158)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1158 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_2 668 2373)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 668 2373 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 1173 1867) (Block.part data5_2 0 668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1173 1867 (by decide +kernel)) (Block.ok.part holds5_2 0 668 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 1848 1192) (Block.part data5_1 0 1173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 1848 1192 (by decide +kernel)) (Block.ok.part holds5_1 0 1173 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1848)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1848 (by decide +kernel))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.part data4_3 1445 2106)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 1445 2106 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_2 2950 601) (Block.part data4_3 0 1445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2950 601 (by decide +kernel)) (Block.ok.part holds4_3 0 1445 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_2 897 2053)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 897 2053 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_1 2523 1028) (Block.part data4_2 0 897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2523 1028 (by decide +kernel)) (Block.ok.part holds4_2 0 897 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_1 649 1874)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 649 1874 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2171 1379) (Block.part data4_1 0 649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2171 1379 (by decide +kernel)) (Block.ok.part holds4_1 0 649 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2171)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2171 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.part data3_6 1398 2319)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_6 1398 2319 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_5 2707 1010) (Block.part data3_6 0 1398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2707 1010 (by decide +kernel)) (Block.ok.part holds3_6 0 1398 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.part data3_5 325 2382)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_5 325 2382 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_4 1643 2074) (Block.part data3_5 0 325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1643 2074 (by decide +kernel)) (Block.ok.part holds3_5 0 325 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_3 2979 738) (Block.part data3_4 0 1643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2979 738 (by decide +kernel)) (Block.ok.part holds3_4 0 1643 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.part data3_3 536 2443)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 536 2443 (by decide +kernel))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_2 1979 1738) (Block.part data3_3 0 536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1979 1738 (by decide +kernel)) (Block.ok.part holds3_3 0 536 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 3368 349) (Block.part data3_2 0 1979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3368 349 (by decide +kernel)) (Block.ok.part holds3_2 0 1979 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_1 1102 2266)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 1102 2266 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2382 1334) (Block.part data3_1 0 1102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2382 1334 (by decide +kernel)) (Block.ok.part holds3_1 0 1102 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2382)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2382 (by decide +kernel))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.part data2_10 720 3089)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_10 720 3089 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_9 1828 1980) (Block.part data2_10 0 720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 1828 1980 (by decide +kernel)) (Block.ok.part holds2_10 0 720 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_8 2796 1013) (Block.part data2_9 0 1828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 2796 1013 (by decide +kernel)) (Block.ok.part holds2_9 0 1828 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_7 3667 141) (Block.part data2_8 0 2796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3667 141 (by decide +kernel)) (Block.ok.part holds2_8 0 2796 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.part data2_7 432 3235)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_7 432 3235 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 940 2869) (Block.part data2_7 0 432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 940 2869 (by decide +kernel)) (Block.ok.part holds2_7 0 432 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 1295 2513) (Block.part data2_6 0 940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1295 2513 (by decide +kernel)) (Block.ok.part holds2_6 0 940 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 1687 2122) (Block.part data2_5 0 1295))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1687 2122 (by decide +kernel)) (Block.ok.part holds2_5 0 1295 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 1994 1814) (Block.part data2_4 0 1687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1994 1814 (by decide +kernel)) (Block.ok.part holds2_4 0 1687 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 2306 1503) (Block.part data2_3 0 1994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2306 1503 (by decide +kernel)) (Block.ok.part holds2_3 0 1994 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2723 1085) (Block.part data2_2 0 2306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2723 1085 (by decide +kernel)) (Block.ok.part holds2_2 0 2306 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3145 663) (Block.part data2_1 0 2723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3145 663 (by decide +kernel)) (Block.ok.part holds2_1 0 2723 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3145)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3145 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_11 3740 37) data1_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 3740 37 (by decide +kernel)) holds1_12)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.part data1_11 142 3598)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_11 142 3598 (by decide +kernel))
