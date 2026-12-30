module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S105S000.Data

/-! Terminal root 16. The kernel checks every transition on 84,924 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S105S000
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

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_0 2568 1073)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 2568 1073 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 1206 1362)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1206 1362 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1206)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1206 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_2 2155 1447)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 2155 1447 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_2 616 1539)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 616 1539 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_1 2487 1114) (Block.part data2_2 0 616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2487 1114 (by decide +kernel)) (Block.ok.part holds2_2 0 616 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_1 609 1878)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 609 1878 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_0 2628 973) (Block.part data2_1 0 609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2628 973 (by decide +kernel)) (Block.ok.part holds2_1 0 609 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 1296 1332)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1296 1332 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1296)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1296 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_6 1540 2347)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_6 1540 2347 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_5 3088 798) (Block.part data1_6 0 1540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3088 798 (by decide +kernel)) (Block.ok.part holds1_6 0 1540 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.part data1_5 377 2711)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 377 2711 (by decide +kernel))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_4 1518 2369) (Block.part data1_5 0 377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1518 2369 (by decide +kernel)) (Block.ok.part holds1_5 0 377 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_3 2686 1200) (Block.part data1_4 0 1518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2686 1200 (by decide +kernel)) (Block.ok.part holds1_4 0 1518 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.part data1_3 164 2522)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 164 2522 (by decide +kernel))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_2 1577 2310) (Block.part data1_3 0 164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1577 2310 (by decide +kernel)) (Block.ok.part holds1_3 0 164 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_1 2996 890) (Block.part data1_2 0 1577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2996 890 (by decide +kernel)) (Block.ok.part holds1_2 0 1577 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.part data1_1 582 2414)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 582 2414 (by decide +kernel))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2150 1736) (Block.part data1_1 0 582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2150 1736 (by decide +kernel)) (Block.ok.part holds1_1 0 582 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2150)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2150 (by decide +kernel))
