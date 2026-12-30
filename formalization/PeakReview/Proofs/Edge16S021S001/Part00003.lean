module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S021S001.Data

/-! Terminal root 16. The kernel checks every transition on 78,553 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S021S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_0 959 876)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 959 876 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 339 620)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 339 620 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 339)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 339 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_2 1508 2271)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 1508 2271 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_1 3443 336) (Block.part data2_2 0 1508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3443 336 (by decide +kernel)) (Block.ok.part holds2_2 0 1508 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_1 1717 1726)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 1717 1726 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_1 61 1656)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 61 1656 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_0 2301 1477) (Block.part data2_1 0 61))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2301 1477 (by decide +kernel)) (Block.ok.part holds2_1 0 61 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 830 1471)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 830 1471 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 830)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 830 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.part data1_6 265 3454)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_6 265 3454 (by decide +kernel))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_5 1017 2702) (Block.part data1_6 0 265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1017 2702 (by decide +kernel)) (Block.ok.part holds1_6 0 265 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_4 2115 1603) (Block.part data1_5 0 1017))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2115 1603 (by decide +kernel)) (Block.ok.part holds1_5 0 1017 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_3 3278 441) (Block.part data1_4 0 2115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3278 441 (by decide +kernel)) (Block.ok.part holds1_4 0 2115 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.part data1_3 748 2530)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 748 2530 (by decide +kernel))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_2 1885 1833) (Block.part data1_3 0 748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1885 1833 (by decide +kernel)) (Block.ok.part holds1_3 0 748 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_1 2925 794) (Block.part data1_2 0 1885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2925 794 (by decide +kernel)) (Block.ok.part holds1_2 0 1885 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.part data1_1 377 2548)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 377 2548 (by decide +kernel))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2008 1710) (Block.part data1_1 0 377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2008 1710 (by decide +kernel)) (Block.ok.part holds1_1 0 377 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2008)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2008 (by decide +kernel))
