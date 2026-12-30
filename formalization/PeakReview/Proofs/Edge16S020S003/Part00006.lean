module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S020S003.Data

/-! Terminal root 16. The kernel checks every transition on 162,460 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020S003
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

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 245 451)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 245 451 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 245)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 245 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_1 793 1295)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 793 1295 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 1876 211) (Block.part data7_1 0 793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 1876 211 (by decide +kernel)) (Block.ok.part holds7_1 0 793 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 991 885)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 991 885 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 991)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 991 (by decide +kernel))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.part data6_3 1598 1965)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 1598 1965 (by decide +kernel))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_2 3413 150) (Block.part data6_3 0 1598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 3413 150 (by decide +kernel)) (Block.ok.part holds6_3 0 1598 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.part data6_2 1902 1511)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 1902 1511 (by decide +kernel))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_2 456 1446)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 456 1446 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_1 2316 1247) (Block.part data6_2 0 456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2316 1247 (by decide +kernel)) (Block.ok.part holds6_2 0 456 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_1 730 1586)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 730 1586 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_0 2961 601) (Block.part data6_1 0 730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2961 601 (by decide +kernel)) (Block.ok.part holds6_1 0 730 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 1474 1487)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1474 1487 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1474)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1474 (by decide +kernel))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.part data5_8 1093 2604)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_8 1093 2604 (by decide +kernel))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_7 2054 1642) (Block.part data5_8 0 1093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 2054 1642 (by decide +kernel)) (Block.ok.part holds5_8 0 1093 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_6 3311 385) (Block.part data5_7 0 2054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 3311 385 (by decide +kernel)) (Block.ok.part holds5_7 0 2054 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.part data5_6 959 2352)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_6 959 2352 (by decide +kernel))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_5 2195 1502) (Block.part data5_6 0 959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 2195 1502 (by decide +kernel)) (Block.ok.part holds5_6 0 959 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_4 3445 251) (Block.part data5_5 0 2195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3445 251 (by decide +kernel)) (Block.ok.part holds5_5 0 2195 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.part data5_4 1177 2268)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 1177 2268 (by decide +kernel))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_3 2736 960) (Block.part data5_4 0 1177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2736 960 (by decide +kernel)) (Block.ok.part holds5_4 0 1177 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_3 500 2236)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 500 2236 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_2 2007 1690) (Block.part data5_3 0 500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2007 1690 (by decide +kernel)) (Block.ok.part holds5_3 0 500 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_1 3484 212) (Block.part data5_2 0 2007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3484 212 (by decide +kernel)) (Block.ok.part holds5_2 0 2007 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_1 1086 2398)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1086 2398 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2336 1360) (Block.part data5_1 0 1086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2336 1360 (by decide +kernel)) (Block.ok.part holds5_1 0 1086 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2336)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2336 (by decide +kernel))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.part data4_13 391 3533)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_13 391 3533 (by decide +kernel))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_12 719 3205) (Block.part data4_13 0 391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 719 3205 (by decide +kernel)) (Block.ok.part holds4_13 0 391 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_11 984 2940) (Block.part data4_12 0 719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 984 2940 (by decide +kernel)) (Block.ok.part holds4_12 0 719 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_10 1214 2710) (Block.part data4_11 0 984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 1214 2710 (by decide +kernel)) (Block.ok.part holds4_11 0 984 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_9 1522 2402) (Block.part data4_10 0 1214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 1522 2402 (by decide +kernel)) (Block.ok.part holds4_10 0 1214 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_8 1949 1975) (Block.part data4_9 0 1522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 1949 1975 (by decide +kernel)) (Block.ok.part holds4_9 0 1522 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_7 2559 1365) (Block.part data4_8 0 1949))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2559 1365 (by decide +kernel)) (Block.ok.part holds4_8 0 1949 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_6 3089 835) (Block.part data4_7 0 2559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 3089 835 (by decide +kernel)) (Block.ok.part holds4_7 0 2559 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_5 3566 358) (Block.part data4_6 0 3089))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3566 358 (by decide +kernel)) (Block.ok.part holds4_6 0 3089 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.part data4_5 114 3452)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_5 114 3452 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 715 3209) (Block.part data4_5 0 114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 715 3209 (by decide +kernel)) (Block.ok.part holds4_5 0 114 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 1508 2416) (Block.part data4_4 0 715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 1508 2416 (by decide +kernel)) (Block.ok.part holds4_4 0 715 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 2269 1655) (Block.part data4_3 0 1508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2269 1655 (by decide +kernel)) (Block.ok.part holds4_3 0 1508 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 2900 1024) (Block.part data4_2 0 2269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2900 1024 (by decide +kernel)) (Block.ok.part holds4_2 0 2269 (by decide +kernel)))
