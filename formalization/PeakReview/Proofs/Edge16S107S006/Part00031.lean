module

public import PeakReview.Proofs.Edge16S107S006.Part00027

/-! Terminal root 16. The kernel checks every transition on 91,081 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_11 1958 1806) (Block.part data2_12 0 2516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 1958 1806 (by decide +kernel)) (Block.ok.part holds2_12 0 2516 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_10 1317 2447) (Block.part data2_11 0 1958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 1317 2447 (by decide +kernel)) (Block.ok.part holds2_11 0 1958 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_9 713 3051) (Block.part data2_10 0 1317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 713 3051 (by decide +kernel)) (Block.ok.part holds2_10 0 1317 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 3727 37) (Block.add data2_8 (Block.part data2_9 0 713)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3727 37 (by decide +kernel)) (Block.ok.add holds2_8 (Block.ok.part holds2_9 0 713 (by decide +kernel))))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 3072 692) (Block.part data2_7 0 3727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 3072 692 (by decide +kernel)) (Block.ok.part holds2_7 0 3727 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 2563 1201) (Block.part data2_6 0 3072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2563 1201 (by decide +kernel)) (Block.ok.part holds2_6 0 3072 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 2073 1691) (Block.part data2_5 0 2563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2073 1691 (by decide +kernel)) (Block.ok.part holds2_5 0 2563 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 1591 2173) (Block.part data2_4 0 2073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1591 2173 (by decide +kernel)) (Block.ok.part holds2_4 0 2073 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 1078 2686) (Block.part data2_3 0 1591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1078 2686 (by decide +kernel)) (Block.ok.part holds2_3 0 1591 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 612 3152) (Block.part data2_2 0 1078))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 612 3152 (by decide +kernel)) (Block.ok.part holds2_2 0 1078 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 612 (by decide +kernel)))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_11 3589 195) data1_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 3589 195 (by decide +kernel)) holds1_12)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_10 3546 238) (Block.part data1_11 0 3589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 3546 238 (by decide +kernel)) (Block.ok.part holds1_11 0 3589 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 3749 35) (Block.part data1_10 0 3546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 3749 35 (by decide +kernel)) (Block.ok.part holds1_10 0 3546 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.part data1_9 69 3680)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_9 69 3680 (by decide +kernel))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 3707 77) (Block.add data1_8 (Block.part data1_9 0 69)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 3707 77 (by decide +kernel)) (Block.ok.add holds1_8 (Block.ok.part holds1_9 0 69 (by decide +kernel))))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 3521 263) (Block.part data1_7 0 3707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 3521 263 (by decide +kernel)) (Block.ok.part holds1_7 0 3707 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 3345 439) (Block.part data1_6 0 3521))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3345 439 (by decide +kernel)) (Block.ok.part holds1_6 0 3521 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 3298 486) (Block.part data1_5 0 3345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3298 486 (by decide +kernel)) (Block.ok.part holds1_5 0 3345 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 3475 309) (Block.part data1_4 0 3298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3475 309 (by decide +kernel)) (Block.ok.part holds1_4 0 3298 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 3650 134) (Block.part data1_3 0 3475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3650 134 (by decide +kernel)) (Block.ok.part holds1_3 0 3475 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3711 73) (Block.part data1_2 0 3650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3711 73 (by decide +kernel)) (Block.ok.part holds1_2 0 3650 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3781 2) (Block.part data1_1 0 3711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3781 2 (by decide +kernel)) (Block.ok.part holds1_1 0 3711 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3781)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3781 (by decide +kernel))
