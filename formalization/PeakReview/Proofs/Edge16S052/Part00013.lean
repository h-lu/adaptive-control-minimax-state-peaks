module

public import PeakReview.Proofs.Edge16S052.Part00006

/-! Terminal root 16. The kernel checks every transition on 165,550 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S052
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_6 2165 1578) (Block.part data23_7 0 1563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 2165 1578 (by decide +kernel)) (Block.ok.part holds23_7 0 1563 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_5 2734 1009) (Block.part data23_6 0 2165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2734 1009 (by decide +kernel)) (Block.ok.part holds23_6 0 2165 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_4 3203 541) (Block.part data23_5 0 2734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3203 541 (by decide +kernel)) (Block.ok.part holds23_5 0 2734 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 3668 75) (Block.part data23_4 0 3203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 3668 75 (by decide +kernel)) (Block.ok.part holds23_4 0 3203 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.part data23_3 465 3203)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_3 465 3203 (by decide +kernel))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 1089 2655) (Block.part data23_3 0 465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 1089 2655 (by decide +kernel)) (Block.ok.part holds23_3 0 465 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 1834 1909) (Block.part data23_2 0 1089))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1834 1909 (by decide +kernel)) (Block.ok.part holds23_2 0 1089 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2830 913) (Block.part data23_1 0 1834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2830 913 (by decide +kernel)) (Block.ok.part holds23_1 0 1834 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2830)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2830 (by decide +kernel))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.part data22_13 1175 2703)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_13 1175 2703 (by decide +kernel))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_12 2140 1738) (Block.part data22_13 0 1175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 2140 1738 (by decide +kernel)) (Block.ok.part holds22_13 0 1175 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_11 3261 616) (Block.part data22_12 0 2140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 3261 616 (by decide +kernel)) (Block.ok.part holds22_12 0 2140 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.part data22_11 327 2934)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_11 327 2934 (by decide +kernel))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_10 1259 2619) (Block.part data22_11 0 327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 1259 2619 (by decide +kernel)) (Block.ok.part holds22_11 0 327 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_9 2261 1617) (Block.part data22_10 0 1259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 2261 1617 (by decide +kernel)) (Block.ok.part holds22_10 0 1259 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_8 3180 697) (Block.part data22_9 0 2261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 3180 697 (by decide +kernel)) (Block.ok.part holds22_9 0 2261 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.part data22_8 221 2959)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_8 221 2959 (by decide +kernel))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_7 990 2888) (Block.part data22_8 0 221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 990 2888 (by decide +kernel)) (Block.ok.part holds22_8 0 221 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_6 1732 2146) (Block.part data22_7 0 990))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1732 2146 (by decide +kernel)) (Block.ok.part holds22_7 0 990 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_5 2427 1450) (Block.part data22_6 0 1732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2427 1450 (by decide +kernel)) (Block.ok.part holds22_6 0 1732 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_4 3149 729) (Block.part data22_5 0 2427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3149 729 (by decide +kernel)) (Block.ok.part holds22_5 0 2427 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.part data22_4 7 3142)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 7 3142 (by decide +kernel))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 610 3268) (Block.part data22_4 0 7))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 610 3268 (by decide +kernel)) (Block.ok.part holds22_4 0 7 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 1301 2576) (Block.part data22_3 0 610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 1301 2576 (by decide +kernel)) (Block.ok.part holds22_3 0 610 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2106 1772) (Block.part data22_2 0 1301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2106 1772 (by decide +kernel)) (Block.ok.part holds22_2 0 1301 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3006 871) (Block.part data22_1 0 2106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3006 871 (by decide +kernel)) (Block.ok.part holds22_1 0 2106 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3006)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3006 (by decide +kernel))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.part data21_17 1559 2343)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_17 1559 2343 (by decide +kernel))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_16 2808 1094) (Block.part data21_17 0 1559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 2808 1094 (by decide +kernel)) (Block.ok.part holds21_17 0 1559 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.part data21_16 82 2726)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_16 82 2726 (by decide +kernel))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_15 1172 2730) (Block.part data21_16 0 82))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 1172 2730 (by decide +kernel)) (Block.ok.part holds21_16 0 82 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_14 2184 1717) (Block.part data21_15 0 1172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 2184 1717 (by decide +kernel)) (Block.ok.part holds21_15 0 1172 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_13 3199 703) (Block.part data21_14 0 2184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 3199 703 (by decide +kernel)) (Block.ok.part holds21_14 0 2184 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.part data21_13 329 2870)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_13 329 2870 (by decide +kernel))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_12 1331 2571) (Block.part data21_13 0 329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 1331 2571 (by decide +kernel)) (Block.ok.part holds21_13 0 329 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_11 2220 1682) (Block.part data21_12 0 1331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2220 1682 (by decide +kernel)) (Block.ok.part holds21_12 0 1331 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_10 3181 720) (Block.part data21_11 0 2220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 3181 720 (by decide +kernel)) (Block.ok.part holds21_11 0 2220 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.part data21_10 74 3107)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_10 74 3107 (by decide +kernel))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_9 745 3157) (Block.part data21_10 0 74))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 745 3157 (by decide +kernel)) (Block.ok.part holds21_10 0 74 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_8 1405 2497) (Block.part data21_9 0 745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1405 2497 (by decide +kernel)) (Block.ok.part holds21_9 0 745 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_7 1939 1962) (Block.part data21_8 0 1405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1939 1962 (by decide +kernel)) (Block.ok.part holds21_8 0 1405 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 2290 1612) (Block.part data21_7 0 1939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2290 1612 (by decide +kernel)) (Block.ok.part holds21_7 0 1939 (by decide +kernel)))
