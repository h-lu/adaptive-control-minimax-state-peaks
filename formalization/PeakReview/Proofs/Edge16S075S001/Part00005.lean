module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S075S001.Data

/-! Terminal root 16. The kernel checks every transition on 131,318 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075S001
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

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 336 287)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 336 287 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 336)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 336 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_1 1162 1272)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1162 1272 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_1 10 1152)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 10 1152 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 1275 1159) (Block.part data4_1 0 10))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 1275 1159 (by decide +kernel)) (Block.ok.part holds4_1 0 10 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1275)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1275 (by decide +kernel))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_3 1255 2387)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 1255 2387 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_2 2823 819) (Block.part data3_3 0 1255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2823 819 (by decide +kernel)) (Block.ok.part holds3_3 0 1255 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_2 871 1952)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 871 1952 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 2499 1143) (Block.part data3_2 0 871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2499 1143 (by decide +kernel)) (Block.ok.part holds3_2 0 871 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_1 449 2050)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 449 2050 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2039 1602) (Block.part data3_1 0 449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2039 1602 (by decide +kernel)) (Block.ok.part holds3_1 0 449 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2039)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2039 (by decide +kernel))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.part data2_6 777 3055)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_6 777 3055 (by decide +kernel))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_5 1823 2009) (Block.part data2_6 0 777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1823 2009 (by decide +kernel)) (Block.ok.part holds2_6 0 777 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_4 3081 750) (Block.part data2_5 0 1823))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 3081 750 (by decide +kernel)) (Block.ok.part holds2_5 0 1823 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_4 509 2572)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_4 509 2572 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_3 1619 2213) (Block.part data2_4 0 509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1619 2213 (by decide +kernel)) (Block.ok.part holds2_4 0 509 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_2 2554 1277) (Block.part data2_3 0 1619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2554 1277 (by decide +kernel)) (Block.ok.part holds2_3 0 1619 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_1 3667 165) (Block.part data2_2 0 2554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3667 165 (by decide +kernel)) (Block.ok.part holds2_2 0 2554 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.part data2_1 1019 2648)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 1019 2648 (by decide +kernel))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 2317 1514) (Block.part data2_1 0 1019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2317 1514 (by decide +kernel)) (Block.ok.part holds2_1 0 1019 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 2317)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 2317 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.part data1_9 432 3507)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_9 432 3507 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_8 968 2971) (Block.part data1_9 0 432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 968 2971 (by decide +kernel)) (Block.ok.part holds1_9 0 432 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_7 1607 2332) (Block.part data1_8 0 968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1607 2332 (by decide +kernel)) (Block.ok.part holds1_8 0 968 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_6 2162 1777) (Block.part data1_7 0 1607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2162 1777 (by decide +kernel)) (Block.ok.part holds1_7 0 1607 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_5 2811 1128) (Block.part data1_6 0 2162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 2811 1128 (by decide +kernel)) (Block.ok.part holds1_6 0 2162 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_4 3373 566) (Block.part data1_5 0 2811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3373 566 (by decide +kernel)) (Block.ok.part holds1_5 0 2811 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.part data1_4 93 3280)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_4 93 3280 (by decide +kernel))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 768 3171) (Block.part data1_4 0 93))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 768 3171 (by decide +kernel)) (Block.ok.part holds1_4 0 93 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 1511 2428) (Block.part data1_3 0 768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1511 2428 (by decide +kernel)) (Block.ok.part holds1_3 0 768 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 2257 1682) (Block.part data1_2 0 1511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2257 1682 (by decide +kernel)) (Block.ok.part holds1_2 0 1511 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3032 907) (Block.part data1_1 0 2257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3032 907 (by decide +kernel)) (Block.ok.part holds1_1 0 2257 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3032)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3032 (by decide +kernel))
