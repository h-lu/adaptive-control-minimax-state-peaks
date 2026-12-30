module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S026S003.Data

/-! Terminal root 16. The kernel checks every transition on 159,203 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 567 590)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 567 590 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 567)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 567 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_1 1427 1161)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1427 1161 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_1 216 1211)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 216 1211 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 1283 1304) (Block.part data5_1 0 216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 1283 1304 (by decide +kernel)) (Block.ok.part holds5_1 0 216 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1283)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1283 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.part data4_3 1748 2075)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 1748 2075 (by decide +kernel))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_2 3617 205) (Block.part data4_3 0 1748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3617 205 (by decide +kernel)) (Block.ok.part holds4_3 0 1748 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_2 1831 1786)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 1831 1786 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_2 46 1785)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 46 1785 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_1 2175 1647) (Block.part data4_2 0 46))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2175 1647 (by decide +kernel)) (Block.ok.part holds4_2 0 46 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_1 421 1754)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 421 1754 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2122 1700) (Block.part data4_1 0 421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2122 1700 (by decide +kernel)) (Block.ok.part holds4_1 0 421 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2122)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2122 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.part data3_7 694 2996)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_7 694 2996 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_6 1391 2298) (Block.part data3_7 0 694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 1391 2298 (by decide +kernel)) (Block.ok.part holds3_7 0 694 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_5 2100 1589) (Block.part data3_6 0 1391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2100 1589 (by decide +kernel)) (Block.ok.part holds3_6 0 1391 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_4 3004 685) (Block.part data3_5 0 2100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3004 685 (by decide +kernel)) (Block.ok.part holds3_5 0 2100 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_4 208 2796)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 208 2796 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_3 1457 2233) (Block.part data3_4 0 208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1457 2233 (by decide +kernel)) (Block.ok.part holds3_4 0 208 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_2 2748 941) (Block.part data3_3 0 1457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2748 941 (by decide +kernel)) (Block.ok.part holds3_3 0 1457 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.part data3_2 284 2464)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 284 2464 (by decide +kernel))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 1466 2223) (Block.part data3_2 0 284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1466 2223 (by decide +kernel)) (Block.ok.part holds3_2 0 284 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2561 1128) (Block.part data3_1 0 1466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2561 1128 (by decide +kernel)) (Block.ok.part holds3_1 0 1466 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2561)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2561 (by decide +kernel))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.part data2_10 285 3731)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_10 285 3731 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_9 705 3310) (Block.part data2_10 0 285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 705 3310 (by decide +kernel)) (Block.ok.part holds2_10 0 285 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_8 1271 2744) (Block.part data2_9 0 705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 1271 2744 (by decide +kernel)) (Block.ok.part holds2_9 0 705 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_7 1821 2195) (Block.part data2_8 0 1271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1821 2195 (by decide +kernel)) (Block.ok.part holds2_8 0 1271 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_6 2347 1668) (Block.part data2_7 0 1821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 2347 1668 (by decide +kernel)) (Block.ok.part holds2_7 0 1821 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_5 2907 1108) (Block.part data2_6 0 2347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2907 1108 (by decide +kernel)) (Block.ok.part holds2_6 0 2347 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_4 3551 464) (Block.part data2_5 0 2907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 3551 464 (by decide +kernel)) (Block.ok.part holds2_5 0 2907 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_4 269 3282)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_4 269 3282 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 1093 2923) (Block.part data2_4 0 269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1093 2923 (by decide +kernel)) (Block.ok.part holds2_4 0 269 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 1937 2078) (Block.part data2_3 0 1093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1937 2078 (by decide +kernel)) (Block.ok.part holds2_3 0 1093 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2704 1311) (Block.part data2_2 0 1937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2704 1311 (by decide +kernel)) (Block.ok.part holds2_2 0 1937 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3390 625) (Block.part data2_1 0 2704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3390 625 (by decide +kernel)) (Block.ok.part holds2_1 0 2704 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3390)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3390 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_11 3277 478) data1_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 3277 478 (by decide +kernel)) holds1_12)

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_10 2890 864) (Block.part data1_11 0 3277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 2890 864 (by decide +kernel)) (Block.ok.part holds1_11 0 3277 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 2556 1199) (Block.part data1_10 0 2890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 2556 1199 (by decide +kernel)) (Block.ok.part holds1_10 0 2890 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 2303 1451) (Block.part data1_9 0 2556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 2303 1451 (by decide +kernel)) (Block.ok.part holds1_9 0 2556 (by decide +kernel)))
