module

public import PeakReview.Proofs.Edge20S005.Part00020

/-! Terminal root 20. The kernel checks every transition on 165,886 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_26 : Block.ok 20 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_23 351 3640) (Block.part data18_24 0 197))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 351 3640 (by decide +kernel)) (Block.ok.part holds18_24 0 197 (by decide +kernel)))

theorem holds17_25 : Block.ok 20 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_22 591 3400) (Block.part data18_23 0 351))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 591 3400 (by decide +kernel)) (Block.ok.part holds18_23 0 351 (by decide +kernel)))

theorem holds17_24 : Block.ok 20 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_21 781 3210) (Block.part data18_22 0 591))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 781 3210 (by decide +kernel)) (Block.ok.part holds18_22 0 591 (by decide +kernel)))

theorem holds17_23 : Block.ok 20 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_20 1093 2898) (Block.part data18_21 0 781))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 1093 2898 (by decide +kernel)) (Block.ok.part holds18_21 0 781 (by decide +kernel)))

theorem holds17_22 : Block.ok 20 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_19 1441 2550) (Block.part data18_20 0 1093))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 1441 2550 (by decide +kernel)) (Block.ok.part holds18_20 0 1093 (by decide +kernel)))

theorem holds17_21 : Block.ok 20 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_18 1793 2198) (Block.part data18_19 0 1441))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 1793 2198 (by decide +kernel)) (Block.ok.part holds18_19 0 1441 (by decide +kernel)))

theorem holds17_20 : Block.ok 20 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_17 2261 1729) (Block.part data18_18 0 1793))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2261 1729 (by decide +kernel)) (Block.ok.part holds18_18 0 1793 (by decide +kernel)))

theorem holds17_19 : Block.ok 20 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_16 2774 1217) (Block.part data18_17 0 2261))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 2774 1217 (by decide +kernel)) (Block.ok.part holds18_17 0 2261 (by decide +kernel)))

theorem holds17_18 : Block.ok 20 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_15 3435 556) (Block.part data18_16 0 2774))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 3435 556 (by decide +kernel)) (Block.ok.part holds18_16 0 2774 (by decide +kernel)))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.part data18_15 114 3321)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_15 114 3321 (by decide +kernel))

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_14 692 3299) (Block.part data18_15 0 114))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 692 3299 (by decide +kernel)) (Block.ok.part holds18_15 0 114 (by decide +kernel)))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_13 1272 2719) (Block.part data18_14 0 692))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 1272 2719 (by decide +kernel)) (Block.ok.part holds18_14 0 692 (by decide +kernel)))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_12 1900 2091) (Block.part data18_13 0 1272))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 1900 2091 (by decide +kernel)) (Block.ok.part holds18_13 0 1272 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_11 2346 1645) (Block.part data18_12 0 1900))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 2346 1645 (by decide +kernel)) (Block.ok.part holds18_12 0 1900 (by decide +kernel)))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_10 2736 1255) (Block.part data18_11 0 2346))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 2736 1255 (by decide +kernel)) (Block.ok.part holds18_11 0 2346 (by decide +kernel)))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_9 3191 800) (Block.part data18_10 0 2736))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3191 800 (by decide +kernel)) (Block.ok.part holds18_10 0 2736 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_8 3466 524) (Block.part data18_9 0 3191))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 3466 524 (by decide +kernel)) (Block.ok.part holds18_9 0 3191 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_7 3634 357) (Block.part data18_8 0 3466))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 3634 357 (by decide +kernel)) (Block.ok.part holds18_8 0 3466 (by decide +kernel)))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_6 3856 135) (Block.part data18_7 0 3634))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 3856 135 (by decide +kernel)) (Block.ok.part holds18_7 0 3634 (by decide +kernel)))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.part data18_6 251 3605)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_6 251 3605 (by decide +kernel))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 753 3238) (Block.part data18_6 0 251))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 753 3238 (by decide +kernel)) (Block.ok.part holds18_6 0 251 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 1234 2757) (Block.part data18_5 0 753))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 1234 2757 (by decide +kernel)) (Block.ok.part holds18_5 0 753 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 1727 2264) (Block.part data18_4 0 1234))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 1727 2264 (by decide +kernel)) (Block.ok.part holds18_4 0 1234 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 2174 1817) (Block.part data18_3 0 1727))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2174 1817 (by decide +kernel)) (Block.ok.part holds18_3 0 1727 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 2711 1280) (Block.part data18_2 0 2174))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 2711 1280 (by decide +kernel)) (Block.ok.part holds18_2 0 2174 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3304 686) (Block.part data18_1 0 2711))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3304 686 (by decide +kernel)) (Block.ok.part holds18_1 0 2711 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3304)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3304 (by decide +kernel))

theorem holds16_28 : Block.ok 20 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_27 3469 497) data17_28)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 3469 497 (by decide +kernel)) holds17_28)

theorem holds16_27 : Block.ok 20 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_26 3023 943) (Block.part data17_27 0 3469))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 3023 943 (by decide +kernel)) (Block.ok.part holds17_27 0 3469 (by decide +kernel)))

theorem holds16_26 : Block.ok 20 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_25 2688 1279) (Block.part data17_26 0 3023))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 2688 1279 (by decide +kernel)) (Block.ok.part holds17_26 0 3023 (by decide +kernel)))

theorem holds16_25 : Block.ok 20 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_24 2504 1462) (Block.part data17_25 0 2688))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 2504 1462 (by decide +kernel)) (Block.ok.part holds17_25 0 2688 (by decide +kernel)))

theorem holds16_24 : Block.ok 20 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_23 2361 1605) (Block.part data17_24 0 2504))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 2361 1605 (by decide +kernel)) (Block.ok.part holds17_24 0 2504 (by decide +kernel)))

theorem holds16_23 : Block.ok 20 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_22 2231 1736) (Block.part data17_23 0 2361))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 2231 1736 (by decide +kernel)) (Block.ok.part holds17_23 0 2361 (by decide +kernel)))

theorem holds16_22 : Block.ok 20 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_21 2051 1915) (Block.part data17_22 0 2231))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 2051 1915 (by decide +kernel)) (Block.ok.part holds17_22 0 2231 (by decide +kernel)))

theorem holds16_21 : Block.ok 20 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_20 1942 2024) (Block.part data17_21 0 2051))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 1942 2024 (by decide +kernel)) (Block.ok.part holds17_21 0 2051 (by decide +kernel)))

theorem holds16_20 : Block.ok 20 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_19 1904 2063) (Block.part data17_20 0 1942))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 1904 2063 (by decide +kernel)) (Block.ok.part holds17_20 0 1942 (by decide +kernel)))

theorem holds16_19 : Block.ok 20 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_18 2002 1964) (Block.part data17_19 0 1904))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 2002 1964 (by decide +kernel)) (Block.ok.part holds17_19 0 1904 (by decide +kernel)))

theorem holds16_18 : Block.ok 20 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_17 2104 1862) (Block.part data17_18 0 2002))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 2104 1862 (by decide +kernel)) (Block.ok.part holds17_18 0 2002 (by decide +kernel)))

theorem holds16_17 : Block.ok 20 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_16 2294 1673) (Block.part data17_17 0 2104))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 2294 1673 (by decide +kernel)) (Block.ok.part holds17_17 0 2104 (by decide +kernel)))

theorem holds16_16 : Block.ok 20 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_15 2341 1625) (Block.part data17_16 0 2294))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 2341 1625 (by decide +kernel)) (Block.ok.part holds17_16 0 2294 (by decide +kernel)))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_14 2371 1595) (Block.part data17_15 0 2341))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 2371 1595 (by decide +kernel)) (Block.ok.part holds17_15 0 2341 (by decide +kernel)))

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_13 2450 1516) (Block.part data17_14 0 2371))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 2450 1516 (by decide +kernel)) (Block.ok.part holds17_14 0 2371 (by decide +kernel)))
