module

public import PeakReview.Proofs.Edge16S104S007.Part00006

/-! Terminal root 16. The kernel checks every transition on 164,491 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_12 880 3041) (Block.part data8_13 0 126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 880 3041 (by decide +kernel)) (Block.ok.part holds8_13 0 126 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_11 1652 2270) (Block.part data8_12 0 880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 1652 2270 (by decide +kernel)) (Block.ok.part holds8_12 0 880 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_10 2449 1473) (Block.part data8_11 0 1652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 2449 1473 (by decide +kernel)) (Block.ok.part holds8_11 0 1652 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_9 3460 462) (Block.part data8_10 0 2449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 3460 462 (by decide +kernel)) (Block.ok.part holds8_10 0 2449 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.part data8_9 496 2964)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_9 496 2964 (by decide +kernel))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_8 1648 2274) (Block.part data8_9 0 496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 1648 2274 (by decide +kernel)) (Block.ok.part holds8_9 0 496 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_7 2793 1129) (Block.part data8_8 0 1648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 2793 1129 (by decide +kernel)) (Block.ok.part holds8_8 0 1648 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_6 3910 11) (Block.part data8_7 0 2793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 3910 11 (by decide +kernel)) (Block.ok.part holds8_7 0 2793 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.part data8_6 1161 2749)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_6 1161 2749 (by decide +kernel))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_5 2244 1678) (Block.part data8_6 0 1161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2244 1678 (by decide +kernel)) (Block.ok.part holds8_6 0 1161 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_4 3606 316) (Block.part data8_5 0 2244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 3606 316 (by decide +kernel)) (Block.ok.part holds8_5 0 2244 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.part data8_4 1045 2561)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_4 1045 2561 (by decide +kernel))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_3 2179 1743) (Block.part data8_4 0 1045))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2179 1743 (by decide +kernel)) (Block.ok.part holds8_4 0 1045 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_2 3239 683) (Block.part data8_3 0 2179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 3239 683 (by decide +kernel)) (Block.ok.part holds8_3 0 2179 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_2 442 2797)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 442 2797 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 1522 2400) (Block.part data8_2 0 442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1522 2400 (by decide +kernel)) (Block.ok.part holds8_2 0 442 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2664 1257) (Block.part data8_1 0 1522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2664 1257 (by decide +kernel)) (Block.ok.part holds8_1 0 1522 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2664)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2664 (by decide +kernel))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.part data7_24 89 3790)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_24 89 3790 (by decide +kernel))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_23 183 3696) (Block.part data7_24 0 89))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 183 3696 (by decide +kernel)) (Block.ok.part holds7_24 0 89 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_22 146 3733) (Block.part data7_23 0 183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 146 3733 (by decide +kernel)) (Block.ok.part holds7_23 0 183 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_21 94 3784) (Block.part data7_22 0 146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 94 3784 (by decide +kernel)) (Block.ok.part holds7_22 0 146 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_20 73 3806) (Block.part data7_21 0 94))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 73 3806 (by decide +kernel)) (Block.ok.part holds7_21 0 94 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_19 49 3830) (Block.part data7_20 0 73))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 49 3830 (by decide +kernel)) (Block.ok.part holds7_20 0 73 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_17 3841 38) (Block.add data7_18 (Block.part data7_19 0 49)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 3841 38 (by decide +kernel)) (Block.ok.add holds7_18 (Block.ok.part holds7_19 0 49 (by decide +kernel))))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.part data7_17 150 3691)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_17 150 3691 (by decide +kernel))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_16 370 3509) (Block.part data7_17 0 150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 370 3509 (by decide +kernel)) (Block.ok.part holds7_17 0 150 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_15 519 3359) (Block.part data7_16 0 370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 519 3359 (by decide +kernel)) (Block.ok.part holds7_16 0 370 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_14 850 3029) (Block.part data7_15 0 519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 850 3029 (by decide +kernel)) (Block.ok.part holds7_15 0 519 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_13 1015 2864) (Block.part data7_14 0 850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 1015 2864 (by decide +kernel)) (Block.ok.part holds7_14 0 850 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_12 1357 2521) (Block.part data7_13 0 1015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 1357 2521 (by decide +kernel)) (Block.ok.part holds7_13 0 1015 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_11 1722 2157) (Block.part data7_12 0 1357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 1722 2157 (by decide +kernel)) (Block.ok.part holds7_12 0 1357 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_10 2106 1773) (Block.part data7_11 0 1722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 2106 1773 (by decide +kernel)) (Block.ok.part holds7_11 0 1722 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_9 2380 1498) (Block.part data7_10 0 2106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 2380 1498 (by decide +kernel)) (Block.ok.part holds7_10 0 2106 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_8 2697 1182) (Block.part data7_9 0 2380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2697 1182 (by decide +kernel)) (Block.ok.part holds7_9 0 2380 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_7 3095 784) (Block.part data7_8 0 2697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3095 784 (by decide +kernel)) (Block.ok.part holds7_8 0 2697 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_6 3417 461) (Block.part data7_7 0 3095))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 3417 461 (by decide +kernel)) (Block.ok.part holds7_7 0 3095 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_5 3793 86) (Block.part data7_6 0 3417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3793 86 (by decide +kernel)) (Block.ok.part holds7_6 0 3417 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.part data7_5 447 3346)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_5 447 3346 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_4 1049 2830) (Block.part data7_5 0 447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1049 2830 (by decide +kernel)) (Block.ok.part holds7_5 0 447 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 1592 2286) (Block.part data7_4 0 1049))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1592 2286 (by decide +kernel)) (Block.ok.part holds7_4 0 1049 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 2196 1683) (Block.part data7_3 0 1592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2196 1683 (by decide +kernel)) (Block.ok.part holds7_3 0 1592 (by decide +kernel)))
