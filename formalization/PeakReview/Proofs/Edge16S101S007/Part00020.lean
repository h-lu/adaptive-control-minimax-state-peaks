module

public import PeakReview.Proofs.Edge16S101S007.Part00013

/-! Terminal root 16. The kernel checks every transition on 165,876 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_30 : Block.ok 16 data8_30 :=
  Block.pass (b := (Block.add (Block.part data9_25 2217 1697) (Block.part data9_26 0 1616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_25 2217 1697 (by decide +kernel)) (Block.ok.part holds9_26 0 1616 (by decide +kernel)))

theorem holds8_29 : Block.ok 16 data8_29 :=
  Block.pass (b := (Block.add (Block.part data9_24 2876 1039) (Block.part data9_25 0 2217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_24 2876 1039 (by decide +kernel)) (Block.ok.part holds9_25 0 2217 (by decide +kernel)))

theorem holds8_28 : Block.ok 16 data8_28 :=
  Block.pass (b := (Block.add (Block.part data9_23 3692 222) (Block.part data9_24 0 2876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_23 3692 222 (by decide +kernel)) (Block.ok.part holds9_24 0 2876 (by decide +kernel)))

theorem holds8_27 : Block.ok 16 data8_27 :=
  Block.pass (b := (Block.part data9_23 606 3086)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_23 606 3086 (by decide +kernel))

theorem holds8_26 : Block.ok 16 data8_26 :=
  Block.pass (b := (Block.add (Block.part data9_22 1374 2541) (Block.part data9_23 0 606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_22 1374 2541 (by decide +kernel)) (Block.ok.part holds9_23 0 606 (by decide +kernel)))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.add (Block.part data9_21 2065 1849) (Block.part data9_22 0 1374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_21 2065 1849 (by decide +kernel)) (Block.ok.part holds9_22 0 1374 (by decide +kernel)))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.add (Block.part data9_20 2942 973) (Block.part data9_21 0 2065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_20 2942 973 (by decide +kernel)) (Block.ok.part holds9_21 0 2065 (by decide +kernel)))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.add (Block.part data9_19 3690 224) (Block.part data9_20 0 2942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_19 3690 224 (by decide +kernel)) (Block.ok.part holds9_20 0 2942 (by decide +kernel)))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.part data9_19 546 3144)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_19 546 3144 (by decide +kernel))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_18 1062 2853) (Block.part data9_19 0 546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_18 1062 2853 (by decide +kernel)) (Block.ok.part holds9_19 0 546 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_17 1423 2491) (Block.part data9_18 0 1062))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 1423 2491 (by decide +kernel)) (Block.ok.part holds9_18 0 1062 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.add (Block.part data9_16 1699 2216) (Block.part data9_17 0 1423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 1699 2216 (by decide +kernel)) (Block.ok.part holds9_17 0 1423 (by decide +kernel)))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.add (Block.part data9_15 2015 1899) (Block.part data9_16 0 1699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 2015 1899 (by decide +kernel)) (Block.ok.part holds9_16 0 1699 (by decide +kernel)))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_14 2182 1733) (Block.part data9_15 0 2015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 2182 1733 (by decide +kernel)) (Block.ok.part holds9_15 0 2015 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_13 2336 1579) (Block.part data9_14 0 2182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 2336 1579 (by decide +kernel)) (Block.ok.part holds9_14 0 2182 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_12 2510 1404) (Block.part data9_13 0 2336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 2510 1404 (by decide +kernel)) (Block.ok.part holds9_13 0 2336 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_11 2784 1131) (Block.part data9_12 0 2510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 2784 1131 (by decide +kernel)) (Block.ok.part holds9_12 0 2510 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_10 3146 768) (Block.part data9_11 0 2784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 3146 768 (by decide +kernel)) (Block.ok.part holds9_11 0 2784 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_9 3559 356) (Block.part data9_10 0 3146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 3559 356 (by decide +kernel)) (Block.ok.part holds9_10 0 3146 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.part data9_9 164 3395)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_9 164 3395 (by decide +kernel))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_8 567 3347) (Block.part data9_9 0 164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 567 3347 (by decide +kernel)) (Block.ok.part holds9_9 0 164 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_7 1001 2914) (Block.part data9_8 0 567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 1001 2914 (by decide +kernel)) (Block.ok.part holds9_8 0 567 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_6 1574 2340) (Block.part data9_7 0 1001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 1574 2340 (by decide +kernel)) (Block.ok.part holds9_7 0 1001 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_5 2304 1611) (Block.part data9_6 0 1574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2304 1611 (by decide +kernel)) (Block.ok.part holds9_6 0 1574 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_4 2944 970) (Block.part data9_5 0 2304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2944 970 (by decide +kernel)) (Block.ok.part holds9_5 0 2304 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 3581 334) (Block.part data9_4 0 2944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 3581 334 (by decide +kernel)) (Block.ok.part holds9_4 0 2944 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_3 367 3214)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 367 3214 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_2 1043 2871) (Block.part data9_3 0 367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1043 2871 (by decide +kernel)) (Block.ok.part holds9_3 0 367 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 1781 2134) (Block.part data9_2 0 1043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1781 2134 (by decide +kernel)) (Block.ok.part holds9_2 0 1043 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2791 1123) (Block.part data9_1 0 1781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2791 1123 (by decide +kernel)) (Block.ok.part holds9_1 0 1781 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2791)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2791 (by decide +kernel))

theorem holds7_33 : Block.ok 16 data7_33 :=
  Block.pass (b := (Block.add (Block.part data8_33 3526 400) data8_34)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_33 3526 400 (by decide +kernel)) holds8_34)

theorem holds7_32 : Block.ok 16 data7_32 :=
  Block.pass (b := (Block.add (Block.part data8_32 3298 628) (Block.part data8_33 0 3526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_32 3298 628 (by decide +kernel)) (Block.ok.part holds8_33 0 3526 (by decide +kernel)))

theorem holds7_31 : Block.ok 16 data7_31 :=
  Block.pass (b := (Block.add (Block.part data8_31 3232 694) (Block.part data8_32 0 3298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_31 3232 694 (by decide +kernel)) (Block.ok.part holds8_32 0 3298 (by decide +kernel)))

theorem holds7_30 : Block.ok 16 data7_30 :=
  Block.pass (b := (Block.add (Block.part data8_30 2949 977) (Block.part data8_31 0 3232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_30 2949 977 (by decide +kernel)) (Block.ok.part holds8_31 0 3232 (by decide +kernel)))

theorem holds7_29 : Block.ok 16 data7_29 :=
  Block.pass (b := (Block.add (Block.part data8_29 3088 838) (Block.part data8_30 0 2949))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_29 3088 838 (by decide +kernel)) (Block.ok.part holds8_30 0 2949 (by decide +kernel)))

theorem holds7_28 : Block.ok 16 data7_28 :=
  Block.pass (b := (Block.add (Block.part data8_28 3242 684) (Block.part data8_29 0 3088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_28 3242 684 (by decide +kernel)) (Block.ok.part holds8_29 0 3088 (by decide +kernel)))

theorem holds7_27 : Block.ok 16 data7_27 :=
  Block.pass (b := (Block.add (Block.part data8_27 3257 669) (Block.part data8_28 0 3242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_27 3257 669 (by decide +kernel)) (Block.ok.part holds8_28 0 3242 (by decide +kernel)))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.add (Block.part data8_26 3192 734) (Block.part data8_27 0 3257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_26 3192 734 (by decide +kernel)) (Block.ok.part holds8_27 0 3257 (by decide +kernel)))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_25 3148 778) (Block.part data8_26 0 3192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_25 3148 778 (by decide +kernel)) (Block.ok.part holds8_26 0 3192 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_24 3026 900) (Block.part data8_25 0 3148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_24 3026 900 (by decide +kernel)) (Block.ok.part holds8_25 0 3148 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_23 2934 992) (Block.part data8_24 0 3026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 2934 992 (by decide +kernel)) (Block.ok.part holds8_24 0 3026 (by decide +kernel)))
