module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S031S002.Data

/-! Terminal root 16. The kernel checks every transition on 88,134 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031S002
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
  Block.pass (b := (Block.part data3_0 771 436)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 771 436 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 370 401)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 370 401 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 370)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 370 (by decide +kernel))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.part data2_2 2383 1278)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 2383 1278 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.part data2_2 1198 1185)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 1198 1185 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_2 60 1138)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 60 1138 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_1 2551 1109) (Block.part data2_2 0 60))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2551 1109 (by decide +kernel)) (Block.ok.part holds2_2 0 60 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_1 1121 1430)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 1121 1430 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_0 3286 374) (Block.part data2_1 0 1121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3286 374 (by decide +kernel)) (Block.ok.part holds2_1 0 1121 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.part data2_0 2005 1281)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 2005 1281 (by decide +kernel))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 961 1044)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 961 1044 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 961)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 961 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_8 792 3017)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_8 792 3017 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_7 1470 2338) (Block.part data1_8 0 792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1470 2338 (by decide +kernel)) (Block.ok.part holds1_8 0 792 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_6 2208 1600) (Block.part data1_7 0 1470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2208 1600 (by decide +kernel)) (Block.ok.part holds1_7 0 1470 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_5 2991 818) (Block.part data1_6 0 2208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 2991 818 (by decide +kernel)) (Block.ok.part holds1_6 0 2208 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_4 3725 83) (Block.part data1_5 0 2991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3725 83 (by decide +kernel)) (Block.ok.part holds1_5 0 2991 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.part data1_4 384 3341)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_4 384 3341 (by decide +kernel))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 829 2979) (Block.part data1_4 0 384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 829 2979 (by decide +kernel)) (Block.ok.part holds1_4 0 384 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 1362 2447) (Block.part data1_3 0 829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1362 2447 (by decide +kernel)) (Block.ok.part holds1_3 0 829 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 1915 1893) (Block.part data1_2 0 1362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 1915 1893 (by decide +kernel)) (Block.ok.part holds1_2 0 1362 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2790 1018) (Block.part data1_1 0 1915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2790 1018 (by decide +kernel)) (Block.ok.part holds1_1 0 1915 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2790)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2790 (by decide +kernel))
