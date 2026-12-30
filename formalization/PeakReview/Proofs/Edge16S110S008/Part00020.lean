module

public import PeakReview.Proofs.Edge16S110S008.Part00013

/-! Terminal root 16. The kernel checks every transition on 166,804 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.add (Block.part data9_14 2712 1251) (Block.part data9_15 0 1508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 2712 1251 (by decide +kernel)) (Block.ok.part holds9_15 0 1508 (by decide +kernel)))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.add (Block.part data9_13 3830 134) (Block.part data9_14 0 2712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 3830 134 (by decide +kernel)) (Block.ok.part holds9_14 0 2712 (by decide +kernel)))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.part data9_13 1159 2671)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_13 1159 2671 (by decide +kernel))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_12 2343 1621) (Block.part data9_13 0 1159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 2343 1621 (by decide +kernel)) (Block.ok.part holds9_13 0 1159 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_11 3453 510) (Block.part data9_12 0 2343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 3453 510 (by decide +kernel)) (Block.ok.part holds9_12 0 2343 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.part data9_11 584 2869)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_11 584 2869 (by decide +kernel))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_10 1359 2605) (Block.part data9_11 0 584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 1359 2605 (by decide +kernel)) (Block.ok.part holds9_11 0 584 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_9 2180 1783) (Block.part data9_10 0 1359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 2180 1783 (by decide +kernel)) (Block.ok.part holds9_10 0 1359 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_8 3086 878) (Block.part data9_9 0 2180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 3086 878 (by decide +kernel)) (Block.ok.part holds9_9 0 2180 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_7 3819 144) (Block.part data9_8 0 3086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 3819 144 (by decide +kernel)) (Block.ok.part holds9_8 0 3086 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.part data9_7 688 3131)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_7 688 3131 (by decide +kernel))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_6 1606 2358) (Block.part data9_7 0 688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 1606 2358 (by decide +kernel)) (Block.ok.part holds9_7 0 688 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_5 2420 1544) (Block.part data9_6 0 1606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2420 1544 (by decide +kernel)) (Block.ok.part holds9_6 0 1606 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_4 3300 663) (Block.part data9_5 0 2420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3300 663 (by decide +kernel)) (Block.ok.part holds9_5 0 2420 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_4 96 3204)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 96 3204 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_3 846 3118) (Block.part data9_4 0 96))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 846 3118 (by decide +kernel)) (Block.ok.part holds9_4 0 96 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_2 1604 2359) (Block.part data9_3 0 846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1604 2359 (by decide +kernel)) (Block.ok.part holds9_3 0 846 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 2444 1520) (Block.part data9_2 0 1604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2444 1520 (by decide +kernel)) (Block.ok.part holds9_2 0 1604 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 3224 739) (Block.part data9_1 0 2444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 3224 739 (by decide +kernel)) (Block.ok.part holds9_1 0 2444 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 3224)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 3224 (by decide +kernel))

theorem holds7_38 : Block.ok 16 data7_38 :=
  Block.pass (b := (Block.part data8_34 318 3697)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_34 318 3697 (by decide +kernel))

theorem holds7_37 : Block.ok 16 data7_37 :=
  Block.pass (b := (Block.add (Block.part data8_33 730 3284) (Block.part data8_34 0 318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_33 730 3284 (by decide +kernel)) (Block.ok.part holds8_34 0 318 (by decide +kernel)))

theorem holds7_36 : Block.ok 16 data7_36 :=
  Block.pass (b := (Block.add (Block.part data8_32 1267 2747) (Block.part data8_33 0 730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_32 1267 2747 (by decide +kernel)) (Block.ok.part holds8_33 0 730 (by decide +kernel)))

theorem holds7_35 : Block.ok 16 data7_35 :=
  Block.pass (b := (Block.add (Block.part data8_31 1698 2316) (Block.part data8_32 0 1267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_31 1698 2316 (by decide +kernel)) (Block.ok.part holds8_32 0 1267 (by decide +kernel)))

theorem holds7_34 : Block.ok 16 data7_34 :=
  Block.pass (b := (Block.add (Block.part data8_30 2188 1826) (Block.part data8_31 0 1698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_30 2188 1826 (by decide +kernel)) (Block.ok.part holds8_31 0 1698 (by decide +kernel)))

theorem holds7_33 : Block.ok 16 data7_33 :=
  Block.pass (b := (Block.add (Block.part data8_29 2876 1138) (Block.part data8_30 0 2188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_29 2876 1138 (by decide +kernel)) (Block.ok.part holds8_30 0 2188 (by decide +kernel)))

theorem holds7_32 : Block.ok 16 data7_32 :=
  Block.pass (b := (Block.add (Block.part data8_28 3351 663) (Block.part data8_29 0 2876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_28 3351 663 (by decide +kernel)) (Block.ok.part holds8_29 0 2876 (by decide +kernel)))

theorem holds7_31 : Block.ok 16 data7_31 :=
  Block.pass (b := (Block.add (Block.part data8_27 3960 54) (Block.part data8_28 0 3351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_27 3960 54 (by decide +kernel)) (Block.ok.part holds8_28 0 3351 (by decide +kernel)))

theorem holds7_30 : Block.ok 16 data7_30 :=
  Block.pass (b := (Block.part data8_27 597 3363)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_27 597 3363 (by decide +kernel))

theorem holds7_29 : Block.ok 16 data7_29 :=
  Block.pass (b := (Block.add (Block.part data8_26 1270 2744) (Block.part data8_27 0 597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_26 1270 2744 (by decide +kernel)) (Block.ok.part holds8_27 0 597 (by decide +kernel)))

theorem holds7_28 : Block.ok 16 data7_28 :=
  Block.pass (b := (Block.add (Block.part data8_25 1910 2104) (Block.part data8_26 0 1270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_25 1910 2104 (by decide +kernel)) (Block.ok.part holds8_26 0 1270 (by decide +kernel)))

theorem holds7_27 : Block.ok 16 data7_27 :=
  Block.pass (b := (Block.add (Block.part data8_24 2469 1545) (Block.part data8_25 0 1910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_24 2469 1545 (by decide +kernel)) (Block.ok.part holds8_25 0 1910 (by decide +kernel)))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.add (Block.part data8_23 2876 1138) (Block.part data8_24 0 2469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 2876 1138 (by decide +kernel)) (Block.ok.part holds8_24 0 2469 (by decide +kernel)))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_22 3294 720) (Block.part data8_23 0 2876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 3294 720 (by decide +kernel)) (Block.ok.part holds8_23 0 2876 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_21 3809 205) (Block.part data8_22 0 3294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 3809 205 (by decide +kernel)) (Block.ok.part holds8_22 0 3294 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.part data8_21 333 3476)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_21 333 3476 (by decide +kernel))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_20 707 3307) (Block.part data8_21 0 333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 707 3307 (by decide +kernel)) (Block.ok.part holds8_21 0 333 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_19 1140 2874) (Block.part data8_20 0 707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 1140 2874 (by decide +kernel)) (Block.ok.part holds8_20 0 707 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_18 1646 2368) (Block.part data8_19 0 1140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 1646 2368 (by decide +kernel)) (Block.ok.part holds8_19 0 1140 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_17 2071 1944) (Block.part data8_18 0 1646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 2071 1944 (by decide +kernel)) (Block.ok.part holds8_18 0 1646 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_16 2434 1580) (Block.part data8_17 0 2071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 2434 1580 (by decide +kernel)) (Block.ok.part holds8_17 0 2071 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_15 2777 1237) (Block.part data8_16 0 2434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 2777 1237 (by decide +kernel)) (Block.ok.part holds8_16 0 2434 (by decide +kernel)))
