module

public import PeakReview.Proofs.Edge16S104S008.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,593 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_8 1144 2817) (Block.part data9_9 0 19))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 1144 2817 (by decide +kernel)) (Block.ok.part holds9_9 0 19 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_7 2220 1741) (Block.part data9_8 0 1144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 2220 1741 (by decide +kernel)) (Block.ok.part holds9_8 0 1144 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_6 3288 672) (Block.part data9_7 0 2220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 3288 672 (by decide +kernel)) (Block.ok.part holds9_7 0 2220 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.part data9_6 566 2722)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 566 2722 (by decide +kernel))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_5 1845 2116) (Block.part data9_6 0 566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 1845 2116 (by decide +kernel)) (Block.ok.part holds9_6 0 566 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_4 3188 773) (Block.part data9_5 0 1845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3188 773 (by decide +kernel)) (Block.ok.part holds9_5 0 1845 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.part data9_4 512 2676)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 512 2676 (by decide +kernel))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 1723 2238) (Block.part data9_4 0 512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1723 2238 (by decide +kernel)) (Block.ok.part holds9_4 0 512 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 2928 1033) (Block.part data9_3 0 1723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2928 1033 (by decide +kernel)) (Block.ok.part holds9_3 0 1723 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_2 277 2651)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 277 2651 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 1509 2452) (Block.part data9_2 0 277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1509 2452 (by decide +kernel)) (Block.ok.part holds9_2 0 277 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2674 1286) (Block.part data9_1 0 1509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2674 1286 (by decide +kernel)) (Block.ok.part holds9_1 0 1509 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2674)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2674 (by decide +kernel))

theorem holds7_29 : Block.ok 16 data7_29 :=
  Block.pass (b := (Block.part data8_25 906 3070)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_25 906 3070 (by decide +kernel))

theorem holds7_28 : Block.ok 16 data7_28 :=
  Block.pass (b := (Block.add (Block.part data8_24 1813 2163) (Block.part data8_25 0 906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_24 1813 2163 (by decide +kernel)) (Block.ok.part holds8_25 0 906 (by decide +kernel)))

theorem holds7_27 : Block.ok 16 data7_27 :=
  Block.pass (b := (Block.add (Block.part data8_23 2331 1644) (Block.part data8_24 0 1813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 2331 1644 (by decide +kernel)) (Block.ok.part holds8_24 0 1813 (by decide +kernel)))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.add (Block.part data8_22 2798 1178) (Block.part data8_23 0 2331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 2798 1178 (by decide +kernel)) (Block.ok.part holds8_23 0 2331 (by decide +kernel)))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_21 3041 934) (Block.part data8_22 0 2798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 3041 934 (by decide +kernel)) (Block.ok.part holds8_22 0 2798 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_20 3456 520) (Block.part data8_21 0 3041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 3456 520 (by decide +kernel)) (Block.ok.part holds8_21 0 3041 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_19 3931 45) (Block.part data8_20 0 3456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 3931 45 (by decide +kernel)) (Block.ok.part holds8_20 0 3456 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.part data8_19 385 3546)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_19 385 3546 (by decide +kernel))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_18 763 3212) (Block.part data8_19 0 385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 763 3212 (by decide +kernel)) (Block.ok.part holds8_19 0 385 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_17 1049 2927) (Block.part data8_18 0 763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 1049 2927 (by decide +kernel)) (Block.ok.part holds8_18 0 763 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_16 1578 2397) (Block.part data8_17 0 1049))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 1578 2397 (by decide +kernel)) (Block.ok.part holds8_17 0 1049 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_15 2249 1727) (Block.part data8_16 0 1578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 2249 1727 (by decide +kernel)) (Block.ok.part holds8_16 0 1578 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_14 2870 1105) (Block.part data8_15 0 2249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 2870 1105 (by decide +kernel)) (Block.ok.part holds8_15 0 2249 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_13 3408 568) (Block.part data8_14 0 2870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 3408 568 (by decide +kernel)) (Block.ok.part holds8_14 0 2870 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.part data8_13 143 3265)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_13 143 3265 (by decide +kernel))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_12 479 3497) (Block.part data8_13 0 143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 479 3497 (by decide +kernel)) (Block.ok.part holds8_13 0 143 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_11 810 3165) (Block.part data8_12 0 479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 810 3165 (by decide +kernel)) (Block.ok.part holds8_12 0 479 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_10 1219 2757) (Block.part data8_11 0 810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 1219 2757 (by decide +kernel)) (Block.ok.part holds8_11 0 810 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_9 1649 2326) (Block.part data8_10 0 1219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 1649 2326 (by decide +kernel)) (Block.ok.part holds8_10 0 1219 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_8 2161 1815) (Block.part data8_9 0 1649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 2161 1815 (by decide +kernel)) (Block.ok.part holds8_9 0 1649 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_7 2555 1420) (Block.part data8_8 0 2161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 2555 1420 (by decide +kernel)) (Block.ok.part holds8_8 0 2161 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_6 2967 1009) (Block.part data8_7 0 2555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2967 1009 (by decide +kernel)) (Block.ok.part holds8_7 0 2555 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_5 3456 520) (Block.part data8_6 0 2967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 3456 520 (by decide +kernel)) (Block.ok.part holds8_6 0 2967 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_4 3971 4) (Block.part data8_5 0 3456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 3971 4 (by decide +kernel)) (Block.ok.part holds8_5 0 3456 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.part data8_4 532 3439)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_4 532 3439 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 1189 2787) (Block.part data8_4 0 532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 1189 2787 (by decide +kernel)) (Block.ok.part holds8_4 0 532 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 1823 2152) (Block.part data8_3 0 1189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 1823 2152 (by decide +kernel)) (Block.ok.part holds8_3 0 1189 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 2501 1475) (Block.part data8_2 0 1823))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2501 1475 (by decide +kernel)) (Block.ok.part holds8_2 0 1823 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3225 750) (Block.part data8_1 0 2501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3225 750 (by decide +kernel)) (Block.ok.part holds8_1 0 2501 (by decide +kernel)))
