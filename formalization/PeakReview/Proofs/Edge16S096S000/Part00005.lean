module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S096S000.Data

/-! Terminal root 16. The kernel checks every transition on 124,734 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096S000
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

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 1537 1178)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1537 1178 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1537)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1537 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_1 1026 1820)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1026 1820 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 1935 910) (Block.part data4_1 0 1026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 1935 910 (by decide +kernel)) (Block.ok.part holds4_1 0 1026 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1935)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1935 (by decide +kernel))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_2 1751 1850)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 1751 1850 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_1 3588 13) (Block.part data3_2 0 1751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3588 13 (by decide +kernel)) (Block.ok.part holds3_2 0 1751 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_1 1986 1602)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 1986 1602 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.part data3_1 447 1539)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 447 1539 (by decide +kernel))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_0 2362 1238) (Block.part data3_1 0 447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2362 1238 (by decide +kernel)) (Block.ok.part holds3_1 0 447 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 889 1473)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 889 1473 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 889)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 889 (by decide +kernel))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.part data2_6 343 3157)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_6 343 3157 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_5 594 2905) (Block.part data2_6 0 343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 594 2905 (by decide +kernel)) (Block.ok.part holds2_6 0 343 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_4 1037 2463) (Block.part data2_5 0 594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1037 2463 (by decide +kernel)) (Block.ok.part holds2_5 0 594 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_3 1477 2022) (Block.part data2_4 0 1037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1477 2022 (by decide +kernel)) (Block.ok.part holds2_4 0 1037 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_2 1994 1506) (Block.part data2_3 0 1477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1994 1506 (by decide +kernel)) (Block.ok.part holds2_3 0 1477 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_1 2812 687) (Block.part data2_2 0 1994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2812 687 (by decide +kernel)) (Block.ok.part holds2_2 0 1994 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.part data2_1 455 2357)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 455 2357 (by decide +kernel))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 1841 1658) (Block.part data2_1 0 455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 1841 1658 (by decide +kernel)) (Block.ok.part holds2_1 0 455 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1841)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1841 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_8 383 3613)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_8 383 3613 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_7 826 3169) (Block.part data1_8 0 383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 826 3169 (by decide +kernel)) (Block.ok.part holds1_8 0 383 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_6 1597 2398) (Block.part data1_7 0 826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1597 2398 (by decide +kernel)) (Block.ok.part holds1_7 0 826 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_5 2188 1808) (Block.part data1_6 0 1597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 2188 1808 (by decide +kernel)) (Block.ok.part holds1_6 0 1597 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_4 2383 1612) (Block.part data1_5 0 2188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2383 1612 (by decide +kernel)) (Block.ok.part holds1_5 0 2188 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_3 2935 1060) (Block.part data1_4 0 2383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2935 1060 (by decide +kernel)) (Block.ok.part holds1_4 0 2383 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_2 3396 600) (Block.part data1_3 0 2935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3396 600 (by decide +kernel)) (Block.ok.part holds1_3 0 2935 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.part data1_2 196 3200)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 196 3200 (by decide +kernel))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 1351 2644) (Block.part data1_2 0 196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 1351 2644 (by decide +kernel)) (Block.ok.part holds1_2 0 196 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2328 1667) (Block.part data1_1 0 1351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2328 1667 (by decide +kernel)) (Block.ok.part holds1_1 0 1351 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2328)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2328 (by decide +kernel))
