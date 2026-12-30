module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S018S001.Data

/-! Terminal root 16. The kernel checks every transition on 73,926 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S018S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 155 700)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 155 700 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 155)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 155 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_1 1810 1285)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 1810 1285 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_1 672 1138)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 672 1138 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_0 2610 485) (Block.part data2_1 0 672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2610 485 (by decide +kernel)) (Block.ok.part holds2_1 0 672 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_0 1627 983)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1627 983 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.part data2_0 1091 536)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1091 536 (by decide +kernel))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 451 640)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 451 640 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 451)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 451 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_6 1070 2510)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_6 1070 2510 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_5 2356 1223) (Block.part data1_6 0 1070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 2356 1223 (by decide +kernel)) (Block.ok.part holds1_6 0 1070 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.part data1_5 11 2345)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 11 2345 (by decide +kernel))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_4 1334 2246) (Block.part data1_5 0 11))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1334 2246 (by decide +kernel)) (Block.ok.part holds1_5 0 11 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_3 2579 1000) (Block.part data1_4 0 1334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2579 1000 (by decide +kernel)) (Block.ok.part holds1_4 0 1334 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.part data1_3 131 2448)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 131 2448 (by decide +kernel))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_2 1344 2236) (Block.part data1_3 0 131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1344 2236 (by decide +kernel)) (Block.ok.part holds1_3 0 131 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_1 2846 733) (Block.part data1_2 0 1344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2846 733 (by decide +kernel)) (Block.ok.part holds1_2 0 1344 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.part data1_1 767 2079)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 767 2079 (by decide +kernel))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2226 1353) (Block.part data1_1 0 767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2226 1353 (by decide +kernel)) (Block.ok.part holds1_1 0 767 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2226)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2226 (by decide +kernel))
