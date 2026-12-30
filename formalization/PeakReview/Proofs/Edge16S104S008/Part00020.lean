module

public import PeakReview.Proofs.Edge16S104S008.Part00013

/-! Terminal root 16. The kernel checks every transition on 165,614 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3225)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3225 (by decide +kernel))

theorem holds6_29 : Block.ok 16 data6_29 :=
  Block.pass (b := (Block.part data7_29 152 3811)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_29 152 3811 (by decide +kernel))

theorem holds6_28 : Block.ok 16 data6_28 :=
  Block.pass (b := (Block.add (Block.part data7_28 285 3677) (Block.part data7_29 0 152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_28 285 3677 (by decide +kernel)) (Block.ok.part holds7_29 0 152 (by decide +kernel)))

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.add (Block.part data7_27 379 3584) (Block.part data7_28 0 285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_27 379 3584 (by decide +kernel)) (Block.ok.part holds7_28 0 285 (by decide +kernel)))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_26 384 3578) (Block.part data7_27 0 379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_26 384 3578 (by decide +kernel)) (Block.ok.part holds7_27 0 379 (by decide +kernel)))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_25 343 3620) (Block.part data7_26 0 384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 343 3620 (by decide +kernel)) (Block.ok.part holds7_26 0 384 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_24 311 3651) (Block.part data7_25 0 343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 311 3651 (by decide +kernel)) (Block.ok.part holds7_25 0 343 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_23 322 3641) (Block.part data7_24 0 311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 322 3641 (by decide +kernel)) (Block.ok.part holds7_24 0 311 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_22 221 3741) (Block.part data7_23 0 322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 221 3741 (by decide +kernel)) (Block.ok.part holds7_23 0 322 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_21 213 3749) (Block.part data7_22 0 221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 213 3749 (by decide +kernel)) (Block.ok.part holds7_22 0 221 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_20 211 3752) (Block.part data7_21 0 213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 211 3752 (by decide +kernel)) (Block.ok.part holds7_21 0 213 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_19 330 3632) (Block.part data7_20 0 211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 330 3632 (by decide +kernel)) (Block.ok.part holds7_20 0 211 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_18 314 3649) (Block.part data7_19 0 330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 314 3649 (by decide +kernel)) (Block.ok.part holds7_19 0 330 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_17 253 3709) (Block.part data7_18 0 314))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 253 3709 (by decide +kernel)) (Block.ok.part holds7_18 0 314 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_16 244 3719) (Block.part data7_17 0 253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 244 3719 (by decide +kernel)) (Block.ok.part holds7_17 0 253 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_15 130 3832) (Block.part data7_16 0 244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 130 3832 (by decide +kernel)) (Block.ok.part holds7_16 0 244 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_14 10 3952) (Block.part data7_15 0 130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 10 3952 (by decide +kernel)) (Block.ok.part holds7_15 0 130 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_12 3749 213) (Block.add data7_13 (Block.part data7_14 0 10)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 3749 213 (by decide +kernel)) (Block.ok.add holds7_13 (Block.ok.part holds7_14 0 10 (by decide +kernel))))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_11 3556 407) (Block.part data7_12 0 3749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 3556 407 (by decide +kernel)) (Block.ok.part holds7_12 0 3749 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_10 3405 557) (Block.part data7_11 0 3556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 3405 557 (by decide +kernel)) (Block.ok.part holds7_11 0 3556 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_9 3268 695) (Block.part data7_10 0 3405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 3268 695 (by decide +kernel)) (Block.ok.part holds7_10 0 3405 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_8 3033 929) (Block.part data7_9 0 3268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 3033 929 (by decide +kernel)) (Block.ok.part holds7_9 0 3268 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_7 2994 968) (Block.part data7_8 0 3033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 2994 968 (by decide +kernel)) (Block.ok.part holds7_8 0 3033 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_6 3081 882) (Block.part data7_7 0 2994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 3081 882 (by decide +kernel)) (Block.ok.part holds7_7 0 2994 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_5 3242 720) (Block.part data7_6 0 3081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3242 720 (by decide +kernel)) (Block.ok.part holds7_6 0 3081 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_4 3389 574) (Block.part data7_5 0 3242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3389 574 (by decide +kernel)) (Block.ok.part holds7_5 0 3242 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 3461 501) (Block.part data7_4 0 3389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3461 501 (by decide +kernel)) (Block.ok.part holds7_4 0 3389 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 3443 520) (Block.part data7_3 0 3461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3443 520 (by decide +kernel)) (Block.ok.part holds7_3 0 3461 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 3500 462) (Block.part data7_2 0 3443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3500 462 (by decide +kernel)) (Block.ok.part holds7_2 0 3443 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3744 218) (Block.part data7_1 0 3500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3744 218 (by decide +kernel)) (Block.ok.part holds7_1 0 3500 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3744)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3744 (by decide +kernel))

theorem holds5_25 : Block.ok 16 data5_25 :=
  Block.pass (b := (Block.add (Block.part data6_28 3684 261) data6_29)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_28 3684 261 (by decide +kernel)) holds6_29)

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_27 3294 650) (Block.part data6_28 0 3684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_27 3294 650 (by decide +kernel)) (Block.ok.part holds6_28 0 3684 (by decide +kernel)))

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_26 2836 1109) (Block.part data6_27 0 3294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_26 2836 1109 (by decide +kernel)) (Block.ok.part holds6_27 0 3294 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_25 2237 1707) (Block.part data6_26 0 2836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 2237 1707 (by decide +kernel)) (Block.ok.part holds6_26 0 2836 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_24 1657 2288) (Block.part data6_25 0 2237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 1657 2288 (by decide +kernel)) (Block.ok.part holds6_25 0 2237 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_23 1017 2927) (Block.part data6_24 0 1657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 1017 2927 (by decide +kernel)) (Block.ok.part holds6_24 0 1657 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_22 442 3503) (Block.part data6_23 0 1017))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 442 3503 (by decide +kernel)) (Block.ok.part holds6_23 0 1017 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_20 3668 277) (Block.add data6_21 (Block.part data6_22 0 442)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 3668 277 (by decide +kernel)) (Block.ok.add holds6_21 (Block.ok.part holds6_22 0 442 (by decide +kernel))))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_19 3034 910) (Block.part data6_20 0 3668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 3034 910 (by decide +kernel)) (Block.ok.part holds6_20 0 3668 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_18 2329 1616) (Block.part data6_19 0 3034))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 2329 1616 (by decide +kernel)) (Block.ok.part holds6_19 0 3034 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_17 1665 2279) (Block.part data6_18 0 2329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 1665 2279 (by decide +kernel)) (Block.ok.part holds6_18 0 2329 (by decide +kernel)))
