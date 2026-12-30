module

public import PeakReview.Proofs.Edge16S104S014.Part00006

/-! Terminal root 16. The kernel checks every transition on 165,806 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.part data9_10 465 2542)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_10 465 2542 (by decide +kernel))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_9 1793 2032) (Block.part data9_10 0 465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 1793 2032 (by decide +kernel)) (Block.ok.part holds9_10 0 465 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_8 3142 684) (Block.part data9_9 0 1793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 3142 684 (by decide +kernel)) (Block.ok.part holds9_9 0 1793 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.part data9_8 556 2586)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 556 2586 (by decide +kernel))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_7 1865 1960) (Block.part data9_8 0 556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 1865 1960 (by decide +kernel)) (Block.ok.part holds9_8 0 556 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_6 3119 707) (Block.part data9_7 0 1865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 3119 707 (by decide +kernel)) (Block.ok.part holds9_7 0 1865 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.part data9_6 399 2720)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 399 2720 (by decide +kernel))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_5 1531 2295) (Block.part data9_6 0 399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 1531 2295 (by decide +kernel)) (Block.ok.part holds9_6 0 399 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_4 2679 1146) (Block.part data9_5 0 1531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2679 1146 (by decide +kernel)) (Block.ok.part holds9_5 0 1531 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.part data9_4 122 2557)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 122 2557 (by decide +kernel))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 1266 2560) (Block.part data9_4 0 122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1266 2560 (by decide +kernel)) (Block.ok.part holds9_4 0 122 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 2387 1438) (Block.part data9_3 0 1266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2387 1438 (by decide +kernel)) (Block.ok.part holds9_3 0 1266 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 3664 162) (Block.part data9_2 0 2387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 3664 162 (by decide +kernel)) (Block.ok.part holds9_2 0 2387 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_1 1259 2405)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 1259 2405 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2565 1260) (Block.part data9_1 0 1259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2565 1260 (by decide +kernel)) (Block.ok.part holds9_1 0 1259 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2565)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2565 (by decide +kernel))

theorem holds7_29 : Block.ok 16 data7_29 :=
  Block.pass (b := (Block.part data8_27 42 3888)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_27 42 3888 (by decide +kernel))

theorem holds7_28 : Block.ok 16 data7_28 :=
  Block.pass (b := (Block.add (Block.part data8_26 234 3696) (Block.part data8_27 0 42))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_26 234 3696 (by decide +kernel)) (Block.ok.part holds8_27 0 42 (by decide +kernel)))

theorem holds7_27 : Block.ok 16 data7_27 :=
  Block.pass (b := (Block.add (Block.part data8_25 322 3607) (Block.part data8_26 0 234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_25 322 3607 (by decide +kernel)) (Block.ok.part holds8_26 0 234 (by decide +kernel)))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.add (Block.part data8_24 379 3551) (Block.part data8_25 0 322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_24 379 3551 (by decide +kernel)) (Block.ok.part holds8_25 0 322 (by decide +kernel)))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_23 446 3483) (Block.part data8_24 0 379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 446 3483 (by decide +kernel)) (Block.ok.part holds8_24 0 379 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_22 515 3415) (Block.part data8_23 0 446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 515 3415 (by decide +kernel)) (Block.ok.part holds8_23 0 446 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_21 771 3158) (Block.part data8_22 0 515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 771 3158 (by decide +kernel)) (Block.ok.part holds8_22 0 515 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_20 1136 2794) (Block.part data8_21 0 771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 1136 2794 (by decide +kernel)) (Block.ok.part holds8_21 0 771 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_19 1413 2516) (Block.part data8_20 0 1136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 1413 2516 (by decide +kernel)) (Block.ok.part holds8_20 0 1136 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_18 1662 2268) (Block.part data8_19 0 1413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 1662 2268 (by decide +kernel)) (Block.ok.part holds8_19 0 1413 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_17 1993 1936) (Block.part data8_18 0 1662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 1993 1936 (by decide +kernel)) (Block.ok.part holds8_18 0 1662 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_16 2252 1678) (Block.part data8_17 0 1993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 2252 1678 (by decide +kernel)) (Block.ok.part holds8_17 0 1993 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_15 2540 1389) (Block.part data8_16 0 2252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 2540 1389 (by decide +kernel)) (Block.ok.part holds8_16 0 2252 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_14 2870 1060) (Block.part data8_15 0 2540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 2870 1060 (by decide +kernel)) (Block.ok.part holds8_15 0 2540 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_13 3287 643) (Block.part data8_14 0 2870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 3287 643 (by decide +kernel)) (Block.ok.part holds8_14 0 2870 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_12 3569 360) (Block.part data8_13 0 3287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 3569 360 (by decide +kernel)) (Block.ok.part holds8_13 0 3287 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_11 3902 28) (Block.part data8_12 0 3569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 3902 28 (by decide +kernel)) (Block.ok.part holds8_12 0 3569 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.part data8_11 406 3496)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_11 406 3496 (by decide +kernel))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_10 699 3230) (Block.part data8_11 0 406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 699 3230 (by decide +kernel)) (Block.ok.part holds8_11 0 406 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_9 991 2939) (Block.part data8_10 0 699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 991 2939 (by decide +kernel)) (Block.ok.part holds8_10 0 699 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_8 1166 2763) (Block.part data8_9 0 991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 1166 2763 (by decide +kernel)) (Block.ok.part holds8_9 0 991 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_7 1254 2676) (Block.part data8_8 0 1166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 1254 2676 (by decide +kernel)) (Block.ok.part holds8_8 0 1166 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_6 1363 2566) (Block.part data8_7 0 1254))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 1363 2566 (by decide +kernel)) (Block.ok.part holds8_7 0 1254 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_5 1572 2358) (Block.part data8_6 0 1363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 1572 2358 (by decide +kernel)) (Block.ok.part holds8_6 0 1363 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_4 1851 2078) (Block.part data8_5 0 1572))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1851 2078 (by decide +kernel)) (Block.ok.part holds8_5 0 1572 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 2227 1703) (Block.part data8_4 0 1851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2227 1703 (by decide +kernel)) (Block.ok.part holds8_4 0 1851 (by decide +kernel)))
