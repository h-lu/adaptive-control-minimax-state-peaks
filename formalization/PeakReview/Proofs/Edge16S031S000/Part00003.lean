module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S031S000.Data

/-! Terminal root 16. The kernel checks every transition on 82,670 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031S000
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
  Block.pass (b := (Block.part data3_0 509 416)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 509 416 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 212 297)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 212 297 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 212)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 212 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.part data2_2 1665 1280)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 1665 1280 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_2 370 1295)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 370 1295 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_1 2101 844) (Block.part data2_2 0 370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2101 844 (by decide +kernel)) (Block.ok.part holds2_2 0 370 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_1 1274 827)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 1274 827 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_1 396 878)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 396 878 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_0 2221 724) (Block.part data2_1 0 396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2221 724 (by decide +kernel)) (Block.ok.part holds2_1 0 396 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 974 1247)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 974 1247 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 974)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 974 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_7 397 3502)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_7 397 3502 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_6 761 3138) (Block.part data1_7 0 397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 761 3138 (by decide +kernel)) (Block.ok.part holds1_7 0 397 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_5 1378 2520) (Block.part data1_6 0 761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1378 2520 (by decide +kernel)) (Block.ok.part holds1_6 0 761 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_4 2172 1727) (Block.part data1_5 0 1378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2172 1727 (by decide +kernel)) (Block.ok.part holds1_5 0 1378 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_3 3193 706) (Block.part data1_4 0 2172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3193 706 (by decide +kernel)) (Block.ok.part holds1_4 0 2172 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.part data1_3 337 2856)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 337 2856 (by decide +kernel))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_2 1666 2232) (Block.part data1_3 0 337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1666 2232 (by decide +kernel)) (Block.ok.part holds1_3 0 337 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_1 3122 777) (Block.part data1_2 0 1666))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3122 777 (by decide +kernel)) (Block.ok.part holds1_2 0 1666 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.part data1_1 640 2482)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 640 2482 (by decide +kernel))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2165 1733) (Block.part data1_1 0 640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2165 1733 (by decide +kernel)) (Block.ok.part holds1_1 0 640 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2165)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2165 (by decide +kernel))
