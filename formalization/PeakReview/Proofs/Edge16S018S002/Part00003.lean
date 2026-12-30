module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S018S002.Data

/-! Terminal root 16. The kernel checks every transition on 79,323 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S018S002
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

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_0 808 767)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 808 767 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 446 362)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 446 362 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 446)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 446 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_2 998 1986)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 998 1986 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_1 2229 754) (Block.part data2_2 0 998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2229 754 (by decide +kernel)) (Block.ok.part holds2_2 0 998 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_1 862 1367)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 862 1367 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_0 2734 249) (Block.part data2_1 0 862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2734 249 (by decide +kernel)) (Block.ok.part holds2_1 0 862 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.part data2_0 1792 942)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1792 942 (by decide +kernel))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 1109 683)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1109 683 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1109)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1109 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_6 687 3151)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_6 687 3151 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_5 1498 2339) (Block.part data1_6 0 687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1498 2339 (by decide +kernel)) (Block.ok.part holds1_6 0 687 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_4 2667 1171) (Block.part data1_5 0 1498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2667 1171 (by decide +kernel)) (Block.ok.part holds1_5 0 1498 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.part data1_4 371 2296)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_4 371 2296 (by decide +kernel))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_3 1973 1864) (Block.part data1_4 0 371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 1973 1864 (by decide +kernel)) (Block.ok.part holds1_4 0 371 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_2 3646 192) (Block.part data1_3 0 1973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3646 192 (by decide +kernel)) (Block.ok.part holds1_3 0 1973 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.part data1_2 1493 2153)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 1493 2153 (by decide +kernel))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_1 3023 814) (Block.part data1_2 0 1493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3023 814 (by decide +kernel)) (Block.ok.part holds1_2 0 1493 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.part data1_1 835 2188)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 835 2188 (by decide +kernel))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2410 1427) (Block.part data1_1 0 835))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2410 1427 (by decide +kernel)) (Block.ok.part holds1_1 0 835 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2410)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2410 (by decide +kernel))
