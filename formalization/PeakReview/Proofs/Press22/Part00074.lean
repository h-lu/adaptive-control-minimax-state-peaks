module

public import PeakReview.Proofs.Press22.Part00068

/-! Terminal root 22. The kernel checks every transition on 145,346 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds31_22 : Block.ok 22 data31_22 :=
  Block.pass (b := (Block.add (Block.part data32_22 3679 377) (Block.part data32_23 0 3936))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_22 3679 377 (by decide +kernel)) (Block.ok.part holds32_23 0 3936 (by decide +kernel)))

theorem holds31_21 : Block.ok 22 data31_21 :=
  Block.pass (b := (Block.add (Block.part data32_21 3570 485) (Block.part data32_22 0 3679))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_21 3570 485 (by decide +kernel)) (Block.ok.part holds32_22 0 3679 (by decide +kernel)))

theorem holds31_20 : Block.ok 22 data31_20 :=
  Block.pass (b := (Block.add (Block.part data32_20 3494 561) (Block.part data32_21 0 3570))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_20 3494 561 (by decide +kernel)) (Block.ok.part holds32_21 0 3570 (by decide +kernel)))

theorem holds31_19 : Block.ok 22 data31_19 :=
  Block.pass (b := (Block.add (Block.part data32_19 3472 584) (Block.part data32_20 0 3494))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_19 3472 584 (by decide +kernel)) (Block.ok.part holds32_20 0 3494 (by decide +kernel)))

theorem holds31_18 : Block.ok 22 data31_18 :=
  Block.pass (b := (Block.add (Block.part data32_18 3480 575) (Block.part data32_19 0 3472))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_18 3480 575 (by decide +kernel)) (Block.ok.part holds32_19 0 3472 (by decide +kernel)))

theorem holds31_17 : Block.ok 22 data31_17 :=
  Block.pass (b := (Block.add (Block.part data32_17 3579 477) (Block.part data32_18 0 3480))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_17 3579 477 (by decide +kernel)) (Block.ok.part holds32_18 0 3480 (by decide +kernel)))

theorem holds31_16 : Block.ok 22 data31_16 :=
  Block.pass (b := (Block.add (Block.part data32_16 3667 388) (Block.part data32_17 0 3579))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_16 3667 388 (by decide +kernel)) (Block.ok.part holds32_17 0 3579 (by decide +kernel)))

theorem holds31_15 : Block.ok 22 data31_15 :=
  Block.pass (b := (Block.add (Block.part data32_15 3661 394) (Block.part data32_16 0 3667))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_15 3661 394 (by decide +kernel)) (Block.ok.part holds32_16 0 3667 (by decide +kernel)))

theorem holds31_14 : Block.ok 22 data31_14 :=
  Block.pass (b := (Block.add (Block.part data32_14 3449 607) (Block.part data32_15 0 3661))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_14 3449 607 (by decide +kernel)) (Block.ok.part holds32_15 0 3661 (by decide +kernel)))

theorem holds31_13 : Block.ok 22 data31_13 :=
  Block.pass (b := (Block.add (Block.part data32_13 3241 814) (Block.part data32_14 0 3449))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_13 3241 814 (by decide +kernel)) (Block.ok.part holds32_14 0 3449 (by decide +kernel)))

theorem holds31_12 : Block.ok 22 data31_12 :=
  Block.pass (b := (Block.add (Block.part data32_12 2887 1169) (Block.part data32_13 0 3241))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_12 2887 1169 (by decide +kernel)) (Block.ok.part holds32_13 0 3241 (by decide +kernel)))

theorem holds31_11 : Block.ok 22 data31_11 :=
  Block.pass (b := (Block.add (Block.part data32_11 2497 1558) (Block.part data32_12 0 2887))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_11 2497 1558 (by decide +kernel)) (Block.ok.part holds32_12 0 2887 (by decide +kernel)))

theorem holds31_10 : Block.ok 22 data31_10 :=
  Block.pass (b := (Block.add (Block.part data32_10 2258 1797) (Block.part data32_11 0 2497))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_10 2258 1797 (by decide +kernel)) (Block.ok.part holds32_11 0 2497 (by decide +kernel)))

theorem holds31_9 : Block.ok 22 data31_9 :=
  Block.pass (b := (Block.add (Block.part data32_9 2039 2017) (Block.part data32_10 0 2258))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_9 2039 2017 (by decide +kernel)) (Block.ok.part holds32_10 0 2258 (by decide +kernel)))

theorem holds31_8 : Block.ok 22 data31_8 :=
  Block.pass (b := (Block.add (Block.part data32_8 1793 2262) (Block.part data32_9 0 2039))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_8 1793 2262 (by decide +kernel)) (Block.ok.part holds32_9 0 2039 (by decide +kernel)))

theorem holds31_7 : Block.ok 22 data31_7 :=
  Block.pass (b := (Block.add (Block.part data32_7 1578 2478) (Block.part data32_8 0 1793))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_7 1578 2478 (by decide +kernel)) (Block.ok.part holds32_8 0 1793 (by decide +kernel)))

theorem holds31_6 : Block.ok 22 data31_6 :=
  Block.pass (b := (Block.add (Block.part data32_6 1152 2903) (Block.part data32_7 0 1578))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_6 1152 2903 (by decide +kernel)) (Block.ok.part holds32_7 0 1578 (by decide +kernel)))

theorem holds31_5 : Block.ok 22 data31_5 :=
  Block.pass (b := (Block.add (Block.part data32_5 968 3087) (Block.part data32_6 0 1152))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_5 968 3087 (by decide +kernel)) (Block.ok.part holds32_6 0 1152 (by decide +kernel)))

theorem holds31_4 : Block.ok 22 data31_4 :=
  Block.pass (b := (Block.add (Block.part data32_4 854 3202) (Block.part data32_5 0 968))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_4 854 3202 (by decide +kernel)) (Block.ok.part holds32_5 0 968 (by decide +kernel)))

theorem holds31_3 : Block.ok 22 data31_3 :=
  Block.pass (b := (Block.add (Block.part data32_3 563 3492) (Block.part data32_4 0 854))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_3 563 3492 (by decide +kernel)) (Block.ok.part holds32_4 0 854 (by decide +kernel)))

theorem holds31_2 : Block.ok 22 data31_2 :=
  Block.pass (b := (Block.add (Block.part data32_2 319 3737) (Block.part data32_3 0 563))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_2 319 3737 (by decide +kernel)) (Block.ok.part holds32_3 0 563 (by decide +kernel)))

theorem holds31_1 : Block.ok 22 data31_1 :=
  Block.pass (b := (Block.add (Block.part data32_1 127 3928) (Block.part data32_2 0 319))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_1 127 3928 (by decide +kernel)) (Block.ok.part holds32_2 0 319 (by decide +kernel)))

theorem holds31_0 : Block.ok 22 data31_0 :=
  Block.pass (b := (Block.add data32_0 (Block.part data32_1 0 127))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add holds32_0 (Block.ok.part holds32_1 0 127 (by decide +kernel)))

theorem holds30_66 : Block.ok 22 data30_66 :=
  Block.pass (b := (Block.part data31_62 1072 2964)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_62 1072 2964 (by decide +kernel))

theorem holds30_65 : Block.ok 22 data30_65 :=
  Block.pass (b := (Block.add (Block.part data31_61 1811 2224) (Block.part data31_62 0 1072))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_61 1811 2224 (by decide +kernel)) (Block.ok.part holds31_62 0 1072 (by decide +kernel)))

theorem holds30_64 : Block.ok 22 data30_64 :=
  Block.pass (b := (Block.add (Block.part data31_60 2509 1526) (Block.part data31_61 0 1811))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_60 2509 1526 (by decide +kernel)) (Block.ok.part holds31_61 0 1811 (by decide +kernel)))

theorem holds30_63 : Block.ok 22 data30_63 :=
  Block.pass (b := (Block.add (Block.part data31_59 3104 931) (Block.part data31_60 0 2509))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_59 3104 931 (by decide +kernel)) (Block.ok.part holds31_60 0 2509 (by decide +kernel)))

theorem holds30_62 : Block.ok 22 data30_62 :=
  Block.pass (b := (Block.add (Block.part data31_58 3717 318) (Block.part data31_59 0 3104))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_58 3717 318 (by decide +kernel)) (Block.ok.part holds31_59 0 3104 (by decide +kernel)))

theorem holds30_61 : Block.ok 22 data30_61 :=
  Block.pass (b := (Block.part data31_58 209 3508)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_58 209 3508 (by decide +kernel))

theorem holds30_60 : Block.ok 22 data30_60 :=
  Block.pass (b := (Block.add (Block.part data31_57 686 3349) (Block.part data31_58 0 209))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_57 686 3349 (by decide +kernel)) (Block.ok.part holds31_58 0 209 (by decide +kernel)))

theorem holds30_59 : Block.ok 22 data30_59 :=
  Block.pass (b := (Block.add (Block.part data31_56 1181 2855) (Block.part data31_57 0 686))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_56 1181 2855 (by decide +kernel)) (Block.ok.part holds31_57 0 686 (by decide +kernel)))

theorem holds30_58 : Block.ok 22 data30_58 :=
  Block.pass (b := (Block.add (Block.part data31_55 1561 2474) (Block.part data31_56 0 1181))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_55 1561 2474 (by decide +kernel)) (Block.ok.part holds31_56 0 1181 (by decide +kernel)))

theorem holds30_57 : Block.ok 22 data30_57 :=
  Block.pass (b := (Block.add (Block.part data31_54 1672 2363) (Block.part data31_55 0 1561))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_54 1672 2363 (by decide +kernel)) (Block.ok.part holds31_55 0 1561 (by decide +kernel)))

theorem holds30_56 : Block.ok 22 data30_56 :=
  Block.pass (b := (Block.add (Block.part data31_53 1846 2189) (Block.part data31_54 0 1672))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_53 1846 2189 (by decide +kernel)) (Block.ok.part holds31_54 0 1672 (by decide +kernel)))

theorem holds30_55 : Block.ok 22 data30_55 :=
  Block.pass (b := (Block.add (Block.part data31_52 2182 1853) (Block.part data31_53 0 1846))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_52 2182 1853 (by decide +kernel)) (Block.ok.part holds31_53 0 1846 (by decide +kernel)))

theorem holds30_54 : Block.ok 22 data30_54 :=
  Block.pass (b := (Block.add (Block.part data31_51 2427 1608) (Block.part data31_52 0 2182))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_51 2427 1608 (by decide +kernel)) (Block.ok.part holds31_52 0 2182 (by decide +kernel)))
