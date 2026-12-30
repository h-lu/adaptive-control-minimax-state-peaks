module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S107S002.Data

/-! Terminal root 16. The kernel checks every transition on 160,850 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1137 1170)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1137 1170 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1137)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1137 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 1465 1977)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1465 1977 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 3065 377) (Block.part data10_1 0 1465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3065 377 (by decide +kernel)) (Block.ok.part holds10_1 0 1465 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1588 1477)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1588 1477 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1588)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1588 (by decide +kernel))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.part data9_3 1932 1787)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 1932 1787 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_2 3591 127) (Block.part data9_3 0 1932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 3591 127 (by decide +kernel)) (Block.ok.part holds9_3 0 1932 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_2 1540 2051)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 1540 2051 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_1 3604 115) (Block.part data9_2 0 1540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 3604 115 (by decide +kernel)) (Block.ok.part holds9_2 0 1540 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_1 1865 1739)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 1865 1739 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_0 3713 5) (Block.part data9_1 0 1865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 3713 5 (by decide +kernel)) (Block.ok.part holds9_1 0 1865 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 1684 2029)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 1684 2029 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1684)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1684 (by decide +kernel))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.part data8_7 1474 2244)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_7 1474 2244 (by decide +kernel))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_6 2933 784) (Block.part data8_7 0 1474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2933 784 (by decide +kernel)) (Block.ok.part holds8_7 0 1474 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.part data8_6 520 2413)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_6 520 2413 (by decide +kernel))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_5 1988 1729) (Block.part data8_6 0 520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 1988 1729 (by decide +kernel)) (Block.ok.part holds8_6 0 520 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_4 3581 136) (Block.part data8_5 0 1988))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 3581 136 (by decide +kernel)) (Block.ok.part holds8_5 0 1988 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.part data8_4 1600 1981)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_4 1600 1981 (by decide +kernel))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_3 3071 647) (Block.part data8_4 0 1600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3071 647 (by decide +kernel)) (Block.ok.part holds8_4 0 1600 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.part data8_3 464 2607)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 464 2607 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_2 1700 2017) (Block.part data8_3 0 464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 1700 2017 (by decide +kernel)) (Block.ok.part holds8_3 0 464 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_1 2911 806) (Block.part data8_2 0 1700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2911 806 (by decide +kernel)) (Block.ok.part holds8_2 0 1700 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 583 2328)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 583 2328 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 1933 1784) (Block.part data8_1 0 583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 1933 1784 (by decide +kernel)) (Block.ok.part holds8_1 0 583 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1933)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1933 (by decide +kernel))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.part data7_12 740 3122)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_12 740 3122 (by decide +kernel))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_11 1604 2258) (Block.part data7_12 0 740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 1604 2258 (by decide +kernel)) (Block.ok.part holds7_12 0 740 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_10 2298 1564) (Block.part data7_11 0 1604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 2298 1564 (by decide +kernel)) (Block.ok.part holds7_11 0 1604 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_9 3077 785) (Block.part data7_10 0 2298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 3077 785 (by decide +kernel)) (Block.ok.part holds7_10 0 2298 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.part data7_9 37 3040)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_9 37 3040 (by decide +kernel))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_8 837 3025) (Block.part data7_9 0 37))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 837 3025 (by decide +kernel)) (Block.ok.part holds7_9 0 37 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_7 1725 2137) (Block.part data7_8 0 837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 1725 2137 (by decide +kernel)) (Block.ok.part holds7_8 0 837 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_6 2519 1343) (Block.part data7_7 0 1725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2519 1343 (by decide +kernel)) (Block.ok.part holds7_7 0 1725 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_5 3199 663) (Block.part data7_6 0 2519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3199 663 (by decide +kernel)) (Block.ok.part holds7_6 0 2519 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_4 3747 115) (Block.part data7_5 0 3199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3747 115 (by decide +kernel)) (Block.ok.part holds7_5 0 3199 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_4 459 3288)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 459 3288 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 932 2930) (Block.part data7_4 0 459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 932 2930 (by decide +kernel)) (Block.ok.part holds7_4 0 459 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 1525 2337) (Block.part data7_3 0 932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1525 2337 (by decide +kernel)) (Block.ok.part holds7_3 0 932 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 2166 1696) (Block.part data7_2 0 1525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2166 1696 (by decide +kernel)) (Block.ok.part holds7_2 0 1525 (by decide +kernel)))
