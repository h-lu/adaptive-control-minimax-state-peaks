module

public import PeakReview.Proofs.Edge16S089.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,675 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_32 3322 639) (Block.part data22_33 0 2362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 3322 639 (by decide +kernel)) (Block.ok.part holds22_33 0 2362 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.part data22_32 517 2805)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_32 517 2805 (by decide +kernel))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_31 1397 2565) (Block.part data22_32 0 517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 1397 2565 (by decide +kernel)) (Block.ok.part holds22_32 0 517 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_30 2178 1783) (Block.part data22_31 0 1397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 2178 1783 (by decide +kernel)) (Block.ok.part holds22_31 0 1397 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_29 2856 1106) (Block.part data22_30 0 2178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 2856 1106 (by decide +kernel)) (Block.ok.part holds22_30 0 2178 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_28 3582 379) (Block.part data22_29 0 2856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 3582 379 (by decide +kernel)) (Block.ok.part holds22_29 0 2856 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.part data22_28 348 3234)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_28 348 3234 (by decide +kernel))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_27 1000 2962) (Block.part data22_28 0 348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 1000 2962 (by decide +kernel)) (Block.ok.part holds22_28 0 348 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_26 1562 2399) (Block.part data22_27 0 1000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 1562 2399 (by decide +kernel)) (Block.ok.part holds22_27 0 1000 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_25 2165 1797) (Block.part data22_26 0 1562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 2165 1797 (by decide +kernel)) (Block.ok.part holds22_26 0 1562 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_24 2800 1161) (Block.part data22_25 0 2165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 2800 1161 (by decide +kernel)) (Block.ok.part holds22_25 0 2165 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_23 3437 525) (Block.part data22_24 0 2800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 3437 525 (by decide +kernel)) (Block.ok.part holds22_24 0 2800 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.part data22_23 147 3290)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_23 147 3290 (by decide +kernel))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_22 687 3274) (Block.part data22_23 0 147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 687 3274 (by decide +kernel)) (Block.ok.part holds22_23 0 147 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_21 1158 2804) (Block.part data22_22 0 687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 1158 2804 (by decide +kernel)) (Block.ok.part holds22_22 0 687 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_20 1609 2352) (Block.part data22_21 0 1158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 1609 2352 (by decide +kernel)) (Block.ok.part holds22_21 0 1158 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_19 2103 1858) (Block.part data22_20 0 1609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 2103 1858 (by decide +kernel)) (Block.ok.part holds22_20 0 1609 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_18 2676 1286) (Block.part data22_19 0 2103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 2676 1286 (by decide +kernel)) (Block.ok.part holds22_19 0 2103 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_17 3404 557) (Block.part data22_18 0 2676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 3404 557 (by decide +kernel)) (Block.ok.part holds22_18 0 2676 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.part data22_17 115 3289)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_17 115 3289 (by decide +kernel))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_16 697 3265) (Block.part data22_17 0 115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 697 3265 (by decide +kernel)) (Block.ok.part holds22_17 0 115 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_15 1220 2741) (Block.part data22_16 0 697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 1220 2741 (by decide +kernel)) (Block.ok.part holds22_16 0 697 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_14 1763 2199) (Block.part data22_15 0 1220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 1763 2199 (by decide +kernel)) (Block.ok.part holds22_15 0 1220 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_13 2234 1727) (Block.part data22_14 0 1763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 2234 1727 (by decide +kernel)) (Block.ok.part holds22_14 0 1763 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_12 2825 1137) (Block.part data22_13 0 2234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 2825 1137 (by decide +kernel)) (Block.ok.part holds22_13 0 2234 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_11 3436 525) (Block.part data22_12 0 2825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 3436 525 (by decide +kernel)) (Block.ok.part holds22_12 0 2825 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.part data22_11 239 3197)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_11 239 3197 (by decide +kernel))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_10 788 3174) (Block.part data22_11 0 239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 788 3174 (by decide +kernel)) (Block.ok.part holds22_11 0 239 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_9 1346 2615) (Block.part data22_10 0 788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1346 2615 (by decide +kernel)) (Block.ok.part holds22_10 0 788 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_8 1682 2280) (Block.part data22_9 0 1346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1682 2280 (by decide +kernel)) (Block.ok.part holds22_9 0 1346 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_7 2106 1855) (Block.part data22_8 0 1682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2106 1855 (by decide +kernel)) (Block.ok.part holds22_8 0 1682 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_6 2575 1387) (Block.part data22_7 0 2106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 2575 1387 (by decide +kernel)) (Block.ok.part holds22_7 0 2106 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_5 3011 950) (Block.part data22_6 0 2575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 3011 950 (by decide +kernel)) (Block.ok.part holds22_6 0 2575 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_4 3576 386) (Block.part data22_5 0 3011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3576 386 (by decide +kernel)) (Block.ok.part holds22_5 0 3011 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.part data22_4 371 3205)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 371 3205 (by decide +kernel))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 1125 2836) (Block.part data22_4 0 371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1125 2836 (by decide +kernel)) (Block.ok.part holds22_4 0 371 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 1880 2082) (Block.part data22_3 0 1125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 1880 2082 (by decide +kernel)) (Block.ok.part holds22_3 0 1125 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2497 1464) (Block.part data22_2 0 1880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2497 1464 (by decide +kernel)) (Block.ok.part holds22_2 0 1880 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3190 771) (Block.part data22_1 0 2497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3190 771 (by decide +kernel)) (Block.ok.part holds22_1 0 2497 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3190)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3190 (by decide +kernel))

theorem holds20_79 : Block.ok 16 data20_79 :=
  Block.pass (b := (Block.part data21_66 1157 2835)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_66 1157 2835 (by decide +kernel))

theorem holds20_78 : Block.ok 16 data20_78 :=
  Block.pass (b := (Block.add (Block.part data21_65 2204 1788) (Block.part data21_66 0 1157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_65 2204 1788 (by decide +kernel)) (Block.ok.part holds21_66 0 1157 (by decide +kernel)))
