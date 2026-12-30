module

public import PeakReview.Proofs.Edge16S101S013.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,236 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_31 : Block.ok 16 data8_31 :=
  Block.pass (b := (Block.part data9_21 425 2688)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_21 425 2688 (by decide +kernel))

theorem holds8_30 : Block.ok 16 data8_30 :=
  Block.pass (b := (Block.add (Block.part data9_20 1748 2223) (Block.part data9_21 0 425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_20 1748 2223 (by decide +kernel)) (Block.ok.part holds9_21 0 425 (by decide +kernel)))

theorem holds8_29 : Block.ok 16 data8_29 :=
  Block.pass (b := (Block.add (Block.part data9_19 2948 1024) (Block.part data9_20 0 1748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_19 2948 1024 (by decide +kernel)) (Block.ok.part holds9_20 0 1748 (by decide +kernel)))

theorem holds8_28 : Block.ok 16 data8_28 :=
  Block.pass (b := (Block.part data9_19 89 2859)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_19 89 2859 (by decide +kernel))

theorem holds8_27 : Block.ok 16 data8_27 :=
  Block.pass (b := (Block.add (Block.part data9_18 1214 2758) (Block.part data9_19 0 89))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_18 1214 2758 (by decide +kernel)) (Block.ok.part holds9_19 0 89 (by decide +kernel)))

theorem holds8_26 : Block.ok 16 data8_26 :=
  Block.pass (b := (Block.add (Block.part data9_17 2452 1520) (Block.part data9_18 0 1214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 2452 1520 (by decide +kernel)) (Block.ok.part holds9_18 0 1214 (by decide +kernel)))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.add (Block.part data9_16 3743 229) (Block.part data9_17 0 2452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 3743 229 (by decide +kernel)) (Block.ok.part holds9_17 0 2452 (by decide +kernel)))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.part data9_16 904 2839)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_16 904 2839 (by decide +kernel))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.add (Block.part data9_15 2024 1947) (Block.part data9_16 0 904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 2024 1947 (by decide +kernel)) (Block.ok.part holds9_16 0 904 (by decide +kernel)))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.add (Block.part data9_14 3375 597) (Block.part data9_15 0 2024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 3375 597 (by decide +kernel)) (Block.ok.part holds9_15 0 2024 (by decide +kernel)))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.part data9_14 919 2456)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_14 919 2456 (by decide +kernel))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_13 2542 1430) (Block.part data9_14 0 919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 2542 1430 (by decide +kernel)) (Block.ok.part holds9_14 0 919 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.part data9_13 283 2259)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_13 283 2259 (by decide +kernel))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.add (Block.part data9_12 1800 2172) (Block.part data9_13 0 283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 1800 2172 (by decide +kernel)) (Block.ok.part holds9_13 0 283 (by decide +kernel)))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_11 3206 766) (Block.part data9_12 0 1800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 3206 766 (by decide +kernel)) (Block.ok.part holds9_12 0 1800 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.part data9_11 384 2822)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_11 384 2822 (by decide +kernel))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_10 1604 2367) (Block.part data9_11 0 384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 1604 2367 (by decide +kernel)) (Block.ok.part holds9_11 0 384 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_9 2903 1069) (Block.part data9_10 0 1604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 2903 1069 (by decide +kernel)) (Block.ok.part holds9_10 0 1604 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.part data9_9 78 2825)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_9 78 2825 (by decide +kernel))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_8 1137 2835) (Block.part data9_9 0 78))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 1137 2835 (by decide +kernel)) (Block.ok.part holds9_9 0 78 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_7 2364 1608) (Block.part data9_8 0 1137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 2364 1608 (by decide +kernel)) (Block.ok.part holds9_8 0 1137 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_6 3692 280) (Block.part data9_7 0 2364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 3692 280 (by decide +kernel)) (Block.ok.part holds9_7 0 2364 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.part data9_6 894 2798)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 894 2798 (by decide +kernel))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_5 1917 2054) (Block.part data9_6 0 894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 1917 2054 (by decide +kernel)) (Block.ok.part holds9_6 0 894 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_4 3060 912) (Block.part data9_5 0 1917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3060 912 (by decide +kernel)) (Block.ok.part holds9_5 0 1917 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.part data9_4 297 2763)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 297 2763 (by decide +kernel))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 1475 2497) (Block.part data9_4 0 297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1475 2497 (by decide +kernel)) (Block.ok.part holds9_4 0 297 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 2926 1046) (Block.part data9_3 0 1475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2926 1046 (by decide +kernel)) (Block.ok.part holds9_3 0 1475 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_2 331 2595)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 331 2595 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 1553 2419) (Block.part data9_2 0 331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1553 2419 (by decide +kernel)) (Block.ok.part holds9_2 0 331 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2835 1136) (Block.part data9_1 0 1553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2835 1136 (by decide +kernel)) (Block.ok.part holds9_1 0 1553 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2835)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2835 (by decide +kernel))

theorem holds7_41 : Block.ok 16 data7_41 :=
  Block.pass (b := (Block.add (Block.part data8_36 3887 119) data8_37)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_36 3887 119 (by decide +kernel)) holds8_37)

theorem holds7_40 : Block.ok 16 data7_40 :=
  Block.pass (b := (Block.add (Block.part data8_35 3773 233) (Block.part data8_36 0 3887))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_35 3773 233 (by decide +kernel)) (Block.ok.part holds8_36 0 3887 (by decide +kernel)))

theorem holds7_39 : Block.ok 16 data7_39 :=
  Block.pass (b := (Block.add (Block.part data8_34 3632 374) (Block.part data8_35 0 3773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_34 3632 374 (by decide +kernel)) (Block.ok.part holds8_35 0 3773 (by decide +kernel)))

theorem holds7_38 : Block.ok 16 data7_38 :=
  Block.pass (b := (Block.add (Block.part data8_33 3477 530) (Block.part data8_34 0 3632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_33 3477 530 (by decide +kernel)) (Block.ok.part holds8_34 0 3632 (by decide +kernel)))

theorem holds7_37 : Block.ok 16 data7_37 :=
  Block.pass (b := (Block.add (Block.part data8_32 3317 689) (Block.part data8_33 0 3477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_32 3317 689 (by decide +kernel)) (Block.ok.part holds8_33 0 3477 (by decide +kernel)))

theorem holds7_36 : Block.ok 16 data7_36 :=
  Block.pass (b := (Block.add (Block.part data8_31 3317 689) (Block.part data8_32 0 3317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_31 3317 689 (by decide +kernel)) (Block.ok.part holds8_32 0 3317 (by decide +kernel)))

theorem holds7_35 : Block.ok 16 data7_35 :=
  Block.pass (b := (Block.add (Block.part data8_30 3409 597) (Block.part data8_31 0 3317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_30 3409 597 (by decide +kernel)) (Block.ok.part holds8_31 0 3317 (by decide +kernel)))

theorem holds7_34 : Block.ok 16 data7_34 :=
  Block.pass (b := (Block.add (Block.part data8_29 3608 399) (Block.part data8_30 0 3409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_29 3608 399 (by decide +kernel)) (Block.ok.part holds8_30 0 3409 (by decide +kernel)))

theorem holds7_33 : Block.ok 16 data7_33 :=
  Block.pass (b := (Block.add (Block.part data8_28 3653 353) (Block.part data8_29 0 3608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_28 3653 353 (by decide +kernel)) (Block.ok.part holds8_29 0 3608 (by decide +kernel)))

theorem holds7_32 : Block.ok 16 data7_32 :=
  Block.pass (b := (Block.add (Block.part data8_27 3796 210) (Block.part data8_28 0 3653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_27 3796 210 (by decide +kernel)) (Block.ok.part holds8_28 0 3653 (by decide +kernel)))
