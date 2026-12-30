module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S084S000.Data

/-! Terminal root 16. The kernel checks every transition on 161,435 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 1898 1469)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 1898 1469 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1898)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1898 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_1 1447 2006)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1447 2006 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_0 3207 246) (Block.part data8_1 0 1447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3207 246 (by decide +kernel)) (Block.ok.part holds8_1 0 1447 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 1732 1475)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1732 1475 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1732)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1732 (by decide +kernel))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.part data7_3 1483 2168)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 1483 2168 (by decide +kernel))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_2 3065 585) (Block.part data7_3 0 1483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3065 585 (by decide +kernel)) (Block.ok.part holds7_3 0 1483 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_2 1163 1902)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 1163 1902 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_1 2978 673) (Block.part data7_2 0 1163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2978 673 (by decide +kernel)) (Block.ok.part holds7_2 0 1163 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_1 884 2094)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 884 2094 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 2779 871) (Block.part data7_1 0 884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2779 871 (by decide +kernel)) (Block.ok.part holds7_1 0 884 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1272 1507)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1272 1507 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1272)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1272 (by decide +kernel))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.part data6_7 533 3124)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_7 533 3124 (by decide +kernel))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_6 1499 2158) (Block.part data6_7 0 533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 1499 2158 (by decide +kernel)) (Block.ok.part holds6_7 0 533 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_5 2455 1202) (Block.part data6_6 0 1499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2455 1202 (by decide +kernel)) (Block.ok.part holds6_6 0 1499 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_4 3595 61) (Block.part data6_5 0 2455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3595 61 (by decide +kernel)) (Block.ok.part holds6_5 0 2455 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.part data6_4 1042 2553)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 1042 2553 (by decide +kernel))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_3 1898 1759) (Block.part data6_4 0 1042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 1898 1759 (by decide +kernel)) (Block.ok.part holds6_4 0 1042 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_2 2656 1001) (Block.part data6_3 0 1898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2656 1001 (by decide +kernel)) (Block.ok.part holds6_3 0 1898 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_1 3511 146) (Block.part data6_2 0 2656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 3511 146 (by decide +kernel)) (Block.ok.part holds6_2 0 2656 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 519 2992)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 519 2992 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 1602 2054) (Block.part data6_1 0 519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 1602 2054 (by decide +kernel)) (Block.ok.part holds6_1 0 519 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1602)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1602 (by decide +kernel))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.part data5_10 260 3628)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_10 260 3628 (by decide +kernel))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_9 422 3465) (Block.part data5_10 0 260))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 422 3465 (by decide +kernel)) (Block.ok.part holds5_10 0 260 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_8 734 3153) (Block.part data5_9 0 422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 734 3153 (by decide +kernel)) (Block.ok.part holds5_9 0 422 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_7 949 2939) (Block.part data5_8 0 734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 949 2939 (by decide +kernel)) (Block.ok.part holds5_8 0 734 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_6 1158 2729) (Block.part data5_7 0 949))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1158 2729 (by decide +kernel)) (Block.ok.part holds5_7 0 949 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_5 1430 2457) (Block.part data5_6 0 1158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 1430 2457 (by decide +kernel)) (Block.ok.part holds5_6 0 1158 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_4 1862 2025) (Block.part data5_5 0 1430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 1862 2025 (by decide +kernel)) (Block.ok.part holds5_5 0 1430 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_3 2318 1570) (Block.part data5_4 0 1862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2318 1570 (by decide +kernel)) (Block.ok.part holds5_4 0 1862 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 2638 1249) (Block.part data5_3 0 2318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2638 1249 (by decide +kernel)) (Block.ok.part holds5_3 0 2318 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 2730 1157) (Block.part data5_2 0 2638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2730 1157 (by decide +kernel)) (Block.ok.part holds5_2 0 2638 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 3087 800) (Block.part data5_1 0 2730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3087 800 (by decide +kernel)) (Block.ok.part holds5_1 0 2730 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 3087)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 3087 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.part data4_11 426 3540)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_11 426 3540 (by decide +kernel))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_10 767 3198) (Block.part data4_11 0 426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 767 3198 (by decide +kernel)) (Block.ok.part holds4_11 0 426 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_9 1276 2689) (Block.part data4_10 0 767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 1276 2689 (by decide +kernel)) (Block.ok.part holds4_10 0 767 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_8 1821 2144) (Block.part data4_9 0 1276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 1821 2144 (by decide +kernel)) (Block.ok.part holds4_9 0 1276 (by decide +kernel)))
