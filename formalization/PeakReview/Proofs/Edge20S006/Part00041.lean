module

public import PeakReview.Proofs.Edge20S006.Part00034

/-! Terminal root 20. The kernel checks every transition on 166,616 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_19 : Block.ok 20 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_19 3210 721) (Block.part data17_20 0 3145))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 3210 721 (by decide +kernel)) (Block.ok.part holds17_20 0 3145 (by decide +kernel)))

theorem holds16_18 : Block.ok 20 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_18 3387 543) (Block.part data17_19 0 3210))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 3387 543 (by decide +kernel)) (Block.ok.part holds17_19 0 3210 (by decide +kernel)))

theorem holds16_17 : Block.ok 20 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_17 3354 577) (Block.part data17_18 0 3387))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 3354 577 (by decide +kernel)) (Block.ok.part holds17_18 0 3387 (by decide +kernel)))

theorem holds16_16 : Block.ok 20 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_16 3224 707) (Block.part data17_17 0 3354))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 3224 707 (by decide +kernel)) (Block.ok.part holds17_17 0 3354 (by decide +kernel)))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_15 3067 863) (Block.part data17_16 0 3224))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 3067 863 (by decide +kernel)) (Block.ok.part holds17_16 0 3224 (by decide +kernel)))

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_14 2882 1049) (Block.part data17_15 0 3067))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 2882 1049 (by decide +kernel)) (Block.ok.part holds17_15 0 3067 (by decide +kernel)))

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_13 2575 1356) (Block.part data17_14 0 2882))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 2575 1356 (by decide +kernel)) (Block.ok.part holds17_14 0 2882 (by decide +kernel)))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_12 2339 1591) (Block.part data17_13 0 2575))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 2339 1591 (by decide +kernel)) (Block.ok.part holds17_13 0 2575 (by decide +kernel)))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_11 2046 1885) (Block.part data17_12 0 2339))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2046 1885 (by decide +kernel)) (Block.ok.part holds17_12 0 2339 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_10 1712 2219) (Block.part data17_11 0 2046))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1712 2219 (by decide +kernel)) (Block.ok.part holds17_11 0 2046 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_9 1409 2521) (Block.part data17_10 0 1712))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 1409 2521 (by decide +kernel)) (Block.ok.part holds17_10 0 1712 (by decide +kernel)))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_8 1061 2870) (Block.part data17_9 0 1409))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 1061 2870 (by decide +kernel)) (Block.ok.part holds17_9 0 1409 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 735 3196) (Block.part data17_8 0 1061))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 735 3196 (by decide +kernel)) (Block.ok.part holds17_8 0 1061 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 439 3491) (Block.part data17_7 0 735))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 439 3491 (by decide +kernel)) (Block.ok.part holds17_7 0 735 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 213 3718) (Block.part data17_6 0 439))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 213 3718 (by decide +kernel)) (Block.ok.part holds17_6 0 439 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_3 3868 62) (Block.add data17_4 (Block.part data17_5 0 213)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3868 62 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 213 (by decide +kernel))))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_2 3714 217) (Block.part data17_3 0 3868))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 3714 217 (by decide +kernel)) (Block.ok.part holds17_3 0 3868 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 3717 214) (Block.part data17_2 0 3714))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 3717 214 (by decide +kernel)) (Block.ok.part holds17_2 0 3714 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3819 111) (Block.part data17_1 0 3717))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3819 111 (by decide +kernel)) (Block.ok.part holds17_1 0 3717 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3819)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3819 (by decide +kernel))

theorem holds15_26 : Block.ok 20 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_28 3373 553) data16_29)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 3373 553 (by decide +kernel)) holds16_29)

theorem holds15_25 : Block.ok 20 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_27 2990 935) (Block.part data16_28 0 3373))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 2990 935 (by decide +kernel)) (Block.ok.part holds16_28 0 3373 (by decide +kernel)))

theorem holds15_24 : Block.ok 20 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_26 2722 1204) (Block.part data16_27 0 2990))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 2722 1204 (by decide +kernel)) (Block.ok.part holds16_27 0 2990 (by decide +kernel)))

theorem holds15_23 : Block.ok 20 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_25 2418 1507) (Block.part data16_26 0 2722))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 2418 1507 (by decide +kernel)) (Block.ok.part holds16_26 0 2722 (by decide +kernel)))

theorem holds15_22 : Block.ok 20 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_24 2087 1839) (Block.part data16_25 0 2418))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 2087 1839 (by decide +kernel)) (Block.ok.part holds16_25 0 2418 (by decide +kernel)))

theorem holds15_21 : Block.ok 20 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_23 1733 2192) (Block.part data16_24 0 2087))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 1733 2192 (by decide +kernel)) (Block.ok.part holds16_24 0 2087 (by decide +kernel)))

theorem holds15_20 : Block.ok 20 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_22 1448 2478) (Block.part data16_23 0 1733))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 1448 2478 (by decide +kernel)) (Block.ok.part holds16_23 0 1733 (by decide +kernel)))

theorem holds15_19 : Block.ok 20 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_21 1150 2775) (Block.part data16_22 0 1448))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 1150 2775 (by decide +kernel)) (Block.ok.part holds16_22 0 1448 (by decide +kernel)))

theorem holds15_18 : Block.ok 20 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_20 738 3188) (Block.part data16_21 0 1150))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 738 3188 (by decide +kernel)) (Block.ok.part holds16_21 0 1150 (by decide +kernel)))

theorem holds15_17 : Block.ok 20 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_19 253 3672) (Block.part data16_20 0 738))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 253 3672 (by decide +kernel)) (Block.ok.part holds16_20 0 738 (by decide +kernel)))

theorem holds15_16 : Block.ok 20 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_17 3732 193) (Block.add data16_18 (Block.part data16_19 0 253)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 3732 193 (by decide +kernel)) (Block.ok.add holds16_18 (Block.ok.part holds16_19 0 253 (by decide +kernel))))

theorem holds15_15 : Block.ok 20 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_16 3274 652) (Block.part data16_17 0 3732))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 3274 652 (by decide +kernel)) (Block.ok.part holds16_17 0 3732 (by decide +kernel)))

theorem holds15_14 : Block.ok 20 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_15 2760 1165) (Block.part data16_16 0 3274))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 2760 1165 (by decide +kernel)) (Block.ok.part holds16_16 0 3274 (by decide +kernel)))

theorem holds15_13 : Block.ok 20 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_14 2284 1642) (Block.part data16_15 0 2760))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 2284 1642 (by decide +kernel)) (Block.ok.part holds16_15 0 2760 (by decide +kernel)))

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_13 1716 2210) (Block.part data16_14 0 2284))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 1716 2210 (by decide +kernel)) (Block.ok.part holds16_14 0 2284 (by decide +kernel)))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_12 1105 2820) (Block.part data16_13 0 1716))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 1105 2820 (by decide +kernel)) (Block.ok.part holds16_13 0 1716 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_11 493 3433) (Block.part data16_12 0 1105))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 493 3433 (by decide +kernel)) (Block.ok.part holds16_12 0 1105 (by decide +kernel)))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_10 12 3913) (Block.part data16_11 0 493))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 12 3913 (by decide +kernel)) (Block.ok.part holds16_11 0 493 (by decide +kernel)))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_8 3322 603) (Block.add data16_9 (Block.part data16_10 0 12)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 3322 603 (by decide +kernel)) (Block.ok.add holds16_9 (Block.ok.part holds16_10 0 12 (by decide +kernel))))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_7 2496 1430) (Block.part data16_8 0 3322))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 2496 1430 (by decide +kernel)) (Block.ok.part holds16_8 0 3322 (by decide +kernel)))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_6 1952 1973) (Block.part data16_7 0 2496))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 1952 1973 (by decide +kernel)) (Block.ok.part holds16_7 0 2496 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 1468 2458) (Block.part data16_6 0 1952))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 1468 2458 (by decide +kernel)) (Block.ok.part holds16_6 0 1952 (by decide +kernel)))
