module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S106S006.Data

/-! Terminal root 16. The kernel checks every transition on 160,045 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106S006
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
  Block.pass (b := (Block.part data7_0 1279 1140)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1279 1140 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1279)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1279 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_1 2222 1564)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 2222 1564 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_1 746 1476)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 746 1476 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_0 3035 751) (Block.part data6_1 0 746))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 3035 751 (by decide +kernel)) (Block.ok.part holds6_1 0 746 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 1512 1523)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1512 1523 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1512)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1512 (by decide +kernel))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.part data5_4 1598 2123)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 1598 2123 (by decide +kernel))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_3 3205 516) (Block.part data5_4 0 1598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3205 516 (by decide +kernel)) (Block.ok.part holds5_4 0 1598 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.part data5_3 1244 1961)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 1244 1961 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_2 2915 805) (Block.part data5_3 0 1244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2915 805 (by decide +kernel)) (Block.ok.part holds5_3 0 1244 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_2 999 1916)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 999 1916 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_1 2529 1192) (Block.part data5_2 0 999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2529 1192 (by decide +kernel)) (Block.ok.part holds5_2 0 999 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_1 567 1962)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 567 1962 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2060 1660) (Block.part data5_1 0 567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2060 1660 (by decide +kernel)) (Block.ok.part holds5_1 0 567 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2060)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2060 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.part data4_8 1496 2239)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_8 1496 2239 (by decide +kernel))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_7 2815 920) (Block.part data4_8 0 1496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2815 920 (by decide +kernel)) (Block.ok.part holds4_8 0 1496 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.part data4_7 457 2358)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_7 457 2358 (by decide +kernel))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_6 1957 1777) (Block.part data4_7 0 457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1957 1777 (by decide +kernel)) (Block.ok.part holds4_7 0 457 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_5 3345 390) (Block.part data4_6 0 1957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3345 390 (by decide +kernel)) (Block.ok.part holds4_6 0 1957 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.part data4_5 985 2360)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_5 985 2360 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_4 2394 1341) (Block.part data4_5 0 985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2394 1341 (by decide +kernel)) (Block.ok.part holds4_5 0 985 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_3 3670 64) (Block.part data4_4 0 2394))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3670 64 (by decide +kernel)) (Block.ok.part holds4_4 0 2394 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_3 1126 2544)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 1126 2544 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_2 2365 1370) (Block.part data4_3 0 1126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2365 1370 (by decide +kernel)) (Block.ok.part holds4_3 0 1126 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_1 3521 214) (Block.part data4_2 0 2365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3521 214 (by decide +kernel)) (Block.ok.part holds4_2 0 2365 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_1 1020 2501)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1020 2501 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2294 1440) (Block.part data4_1 0 1020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2294 1440 (by decide +kernel)) (Block.ok.part holds4_1 0 1020 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2294)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2294 (by decide +kernel))

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.part data3_13 743 3012)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_13 743 3012 (by decide +kernel))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_12 1444 2311) (Block.part data3_13 0 743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 1444 2311 (by decide +kernel)) (Block.ok.part holds3_13 0 743 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_11 2040 1715) (Block.part data3_12 0 1444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 2040 1715 (by decide +kernel)) (Block.ok.part holds3_12 0 1444 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_10 2561 1194) (Block.part data3_11 0 2040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 2561 1194 (by decide +kernel)) (Block.ok.part holds3_11 0 2040 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_9 3065 690) (Block.part data3_10 0 2561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 3065 690 (by decide +kernel)) (Block.ok.part holds3_10 0 2561 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_8 3429 326) (Block.part data3_9 0 3065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3429 326 (by decide +kernel)) (Block.ok.part holds3_9 0 3065 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.part data3_8 32 3397)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_8 32 3397 (by decide +kernel))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_7 343 3412) (Block.part data3_8 0 32))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 343 3412 (by decide +kernel)) (Block.ok.part holds3_8 0 32 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 699 3056) (Block.part data3_7 0 343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 699 3056 (by decide +kernel)) (Block.ok.part holds3_7 0 343 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 1077 2678) (Block.part data3_6 0 699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1077 2678 (by decide +kernel)) (Block.ok.part holds3_6 0 699 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 1450 2305) (Block.part data3_5 0 1077))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1450 2305 (by decide +kernel)) (Block.ok.part holds3_5 0 1077 (by decide +kernel)))
