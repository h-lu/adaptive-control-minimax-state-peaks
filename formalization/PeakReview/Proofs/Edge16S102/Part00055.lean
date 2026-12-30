module

public import PeakReview.Proofs.Edge16S102.Part00048

/-! Terminal root 16. The kernel checks every transition on 167,518 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_45 3141 823) (Block.part data21_46 0 3622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 3141 823 (by decide +kernel)) (Block.ok.part holds21_46 0 3622 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_44 2604 1361) (Block.part data21_45 0 3141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 2604 1361 (by decide +kernel)) (Block.ok.part holds21_45 0 3141 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_43 2035 1929) (Block.part data21_44 0 2604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 2035 1929 (by decide +kernel)) (Block.ok.part holds21_44 0 2604 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_42 1536 2429) (Block.part data21_43 0 2035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 1536 2429 (by decide +kernel)) (Block.ok.part holds21_43 0 2035 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_41 1077 2888) (Block.part data21_42 0 1536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 1077 2888 (by decide +kernel)) (Block.ok.part holds21_42 0 1536 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_40 494 3470) (Block.part data21_41 0 1077))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 494 3470 (by decide +kernel)) (Block.ok.part holds21_41 0 1077 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_38 3954 10) (Block.add data21_39 (Block.part data21_40 0 494)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 3954 10 (by decide +kernel)) (Block.ok.add holds21_39 (Block.ok.part holds21_40 0 494 (by decide +kernel))))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_37 3585 380) (Block.part data21_38 0 3954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 3585 380 (by decide +kernel)) (Block.ok.part holds21_38 0 3954 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_36 3200 764) (Block.part data21_37 0 3585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 3200 764 (by decide +kernel)) (Block.ok.part holds21_37 0 3585 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_35 2971 994) (Block.part data21_36 0 3200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 2971 994 (by decide +kernel)) (Block.ok.part holds21_36 0 3200 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_34 2645 1319) (Block.part data21_35 0 2971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 2645 1319 (by decide +kernel)) (Block.ok.part holds21_35 0 2971 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_33 2338 1627) (Block.part data21_34 0 2645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 2338 1627 (by decide +kernel)) (Block.ok.part holds21_34 0 2645 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_32 2203 1762) (Block.part data21_33 0 2338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 2203 1762 (by decide +kernel)) (Block.ok.part holds21_33 0 2338 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_31 2053 1911) (Block.part data21_32 0 2203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 2053 1911 (by decide +kernel)) (Block.ok.part holds21_32 0 2203 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_30 1830 2135) (Block.part data21_31 0 2053))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 1830 2135 (by decide +kernel)) (Block.ok.part holds21_31 0 2053 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_29 1799 2165) (Block.part data21_30 0 1830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 1799 2165 (by decide +kernel)) (Block.ok.part holds21_30 0 1830 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_28 1805 2160) (Block.part data21_29 0 1799))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 1805 2160 (by decide +kernel)) (Block.ok.part holds21_29 0 1799 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_27 1724 2240) (Block.part data21_28 0 1805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 1724 2240 (by decide +kernel)) (Block.ok.part holds21_28 0 1805 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_26 1750 2215) (Block.part data21_27 0 1724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 1750 2215 (by decide +kernel)) (Block.ok.part holds21_27 0 1724 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_25 1712 2252) (Block.part data21_26 0 1750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 1712 2252 (by decide +kernel)) (Block.ok.part holds21_26 0 1750 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_24 1729 2236) (Block.part data21_25 0 1712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 1729 2236 (by decide +kernel)) (Block.ok.part holds21_25 0 1712 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_23 1777 2188) (Block.part data21_24 0 1729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 1777 2188 (by decide +kernel)) (Block.ok.part holds21_24 0 1729 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_22 1836 2128) (Block.part data21_23 0 1777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 1836 2128 (by decide +kernel)) (Block.ok.part holds21_23 0 1777 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_21 2071 1894) (Block.part data21_22 0 1836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 2071 1894 (by decide +kernel)) (Block.ok.part holds21_22 0 1836 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_20 2281 1683) (Block.part data21_21 0 2071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 2281 1683 (by decide +kernel)) (Block.ok.part holds21_21 0 2071 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_19 2519 1446) (Block.part data21_20 0 2281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 2519 1446 (by decide +kernel)) (Block.ok.part holds21_20 0 2281 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_18 2859 1105) (Block.part data21_19 0 2519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 2859 1105 (by decide +kernel)) (Block.ok.part holds21_19 0 2519 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_17 3139 826) (Block.part data21_18 0 2859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 3139 826 (by decide +kernel)) (Block.ok.part holds21_18 0 2859 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_16 3463 502) (Block.part data21_17 0 3139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 3463 502 (by decide +kernel)) (Block.ok.part holds21_17 0 3139 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_15 3677 287) (Block.part data21_16 0 3463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 3677 287 (by decide +kernel)) (Block.ok.part holds21_16 0 3463 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_14 3858 107) (Block.part data21_15 0 3677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 3858 107 (by decide +kernel)) (Block.ok.part holds21_15 0 3677 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.part data21_14 94 3764)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_14 94 3764 (by decide +kernel))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_13 265 3699) (Block.part data21_14 0 94))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 265 3699 (by decide +kernel)) (Block.ok.part holds21_14 0 94 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_12 477 3488) (Block.part data21_13 0 265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 477 3488 (by decide +kernel)) (Block.ok.part holds21_13 0 265 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_11 574 3390) (Block.part data21_12 0 477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 574 3390 (by decide +kernel)) (Block.ok.part holds21_12 0 477 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_10 636 3329) (Block.part data21_11 0 574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 636 3329 (by decide +kernel)) (Block.ok.part holds21_11 0 574 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_9 661 3303) (Block.part data21_10 0 636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 661 3303 (by decide +kernel)) (Block.ok.part holds21_10 0 636 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_8 571 3394) (Block.part data21_9 0 661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 571 3394 (by decide +kernel)) (Block.ok.part holds21_9 0 661 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_7 618 3347) (Block.part data21_8 0 571))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 618 3347 (by decide +kernel)) (Block.ok.part holds21_8 0 571 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_6 689 3275) (Block.part data21_7 0 618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 689 3275 (by decide +kernel)) (Block.ok.part holds21_7 0 618 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_5 750 3215) (Block.part data21_6 0 689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 750 3215 (by decide +kernel)) (Block.ok.part holds21_6 0 689 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_4 827 3137) (Block.part data21_5 0 750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 827 3137 (by decide +kernel)) (Block.ok.part holds21_5 0 750 (by decide +kernel)))
