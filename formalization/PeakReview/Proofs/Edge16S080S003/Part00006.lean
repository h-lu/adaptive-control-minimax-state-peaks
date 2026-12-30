module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S080S003.Data

/-! Terminal root 16. The kernel checks every transition on 160,104 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.part data4_0 2450 452)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 2450 452 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_0 1973 477)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1973 477 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_0 1555 418)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1555 418 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_0 1177 378)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1177 378 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_0 814 363)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 814 363 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 380 434)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 380 434 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 380)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 380 (by decide +kernel))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.part data3_6 1802 1864)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_6 1802 1864 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_5 3473 193) (Block.part data3_6 0 1802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3473 193 (by decide +kernel)) (Block.ok.part holds3_6 0 1802 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.part data3_5 1324 2149)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_5 1324 2149 (by decide +kernel))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_4 2644 1022) (Block.part data3_5 0 1324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2644 1022 (by decide +kernel)) (Block.ok.part holds3_5 0 1324 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.part data3_4 217 2427)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 217 2427 (by decide +kernel))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_3 1262 2404) (Block.part data3_4 0 217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1262 2404 (by decide +kernel)) (Block.ok.part holds3_4 0 217 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_2 2478 1188) (Block.part data3_3 0 1262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2478 1188 (by decide +kernel)) (Block.ok.part holds3_3 0 1262 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_2 416 2062)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 416 2062 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 2090 1576) (Block.part data3_2 0 416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2090 1576 (by decide +kernel)) (Block.ok.part holds3_2 0 416 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_1 123 1967)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 123 1967 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 1940 1726) (Block.part data3_1 0 123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 1940 1726 (by decide +kernel)) (Block.ok.part holds3_1 0 123 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1940)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1940 (by decide +kernel))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.part data2_11 248 3662)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_11 248 3662 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_10 650 3260) (Block.part data2_11 0 248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 650 3260 (by decide +kernel)) (Block.ok.part holds2_11 0 248 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 890 3019) (Block.part data2_10 0 650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 890 3019 (by decide +kernel)) (Block.ok.part holds2_10 0 650 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 1030 2880) (Block.part data2_9 0 890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 1030 2880 (by decide +kernel)) (Block.ok.part holds2_9 0 890 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 1168 2741) (Block.part data2_8 0 1030))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1168 2741 (by decide +kernel)) (Block.ok.part holds2_8 0 1030 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 1286 2624) (Block.part data2_7 0 1168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1286 2624 (by decide +kernel)) (Block.ok.part holds2_7 0 1168 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 1332 2578) (Block.part data2_6 0 1286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1332 2578 (by decide +kernel)) (Block.ok.part holds2_6 0 1286 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 1570 2339) (Block.part data2_5 0 1332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1570 2339 (by decide +kernel)) (Block.ok.part holds2_5 0 1332 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 1938 1972) (Block.part data2_4 0 1570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1938 1972 (by decide +kernel)) (Block.ok.part holds2_4 0 1570 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 2476 1433) (Block.part data2_3 0 1938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2476 1433 (by decide +kernel)) (Block.ok.part holds2_3 0 1938 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2894 1016) (Block.part data2_2 0 2476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2894 1016 (by decide +kernel)) (Block.ok.part holds2_2 0 2476 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3401 508) (Block.part data2_1 0 2894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3401 508 (by decide +kernel)) (Block.ok.part holds2_1 0 2894 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3401)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3401 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_11 3344 433) data1_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 3344 433 (by decide +kernel)) holds1_12)

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_10 2885 892) (Block.part data1_11 0 3344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 2885 892 (by decide +kernel)) (Block.ok.part holds1_11 0 3344 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_9 2474 1304) (Block.part data1_10 0 2885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 2474 1304 (by decide +kernel)) (Block.ok.part holds1_10 0 2885 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_8 1848 1929) (Block.part data1_9 0 2474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 1848 1929 (by decide +kernel)) (Block.ok.part holds1_9 0 2474 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_7 971 2806) (Block.part data1_8 0 1848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 971 2806 (by decide +kernel)) (Block.ok.part holds1_8 0 1848 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_6 130 3648) (Block.part data1_7 0 971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 130 3648 (by decide +kernel)) (Block.ok.part holds1_7 0 971 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 3020 757) (Block.add data1_5 (Block.part data1_6 0 130)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3020 757 (by decide +kernel)) (Block.ok.add holds1_5 (Block.ok.part holds1_6 0 130 (by decide +kernel))))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 2149 1629) (Block.part data1_4 0 3020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2149 1629 (by decide +kernel)) (Block.ok.part holds1_4 0 3020 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 1278 2499) (Block.part data1_3 0 2149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1278 2499 (by decide +kernel)) (Block.ok.part holds1_3 0 2149 (by decide +kernel)))
