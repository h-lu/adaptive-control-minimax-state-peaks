module

public import PeakReview.Proofs.Edge20S008.Part00034

/-! Terminal root 20. The kernel checks every transition on 168,424 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_20 : Block.ok 20 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_18 2242 1759) (Block.part data18_19 0 1871))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 2242 1759 (by decide +kernel)) (Block.ok.part holds18_19 0 1871 (by decide +kernel)))

theorem holds17_19 : Block.ok 20 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_17 2737 1264) (Block.part data18_18 0 2242))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2737 1264 (by decide +kernel)) (Block.ok.part holds18_18 0 2242 (by decide +kernel)))

theorem holds17_18 : Block.ok 20 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_16 3153 848) (Block.part data18_17 0 2737))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 3153 848 (by decide +kernel)) (Block.ok.part holds18_17 0 2737 (by decide +kernel)))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_15 3531 470) (Block.part data18_16 0 3153))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 3531 470 (by decide +kernel)) (Block.ok.part holds18_16 0 3153 (by decide +kernel)))

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_14 3912 88) (Block.part data18_15 0 3531))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3912 88 (by decide +kernel)) (Block.ok.part holds18_15 0 3531 (by decide +kernel)))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.part data18_14 199 3713)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_14 199 3713 (by decide +kernel))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_13 300 3701) (Block.part data18_14 0 199))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 300 3701 (by decide +kernel)) (Block.ok.part holds18_14 0 199 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_12 456 3545) (Block.part data18_13 0 300))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 456 3545 (by decide +kernel)) (Block.ok.part holds18_13 0 300 (by decide +kernel)))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_11 818 3183) (Block.part data18_12 0 456))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 818 3183 (by decide +kernel)) (Block.ok.part holds18_12 0 456 (by decide +kernel)))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_10 1342 2659) (Block.part data18_11 0 818))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 1342 2659 (by decide +kernel)) (Block.ok.part holds18_11 0 818 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_9 1950 2051) (Block.part data18_10 0 1342))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 1950 2051 (by decide +kernel)) (Block.ok.part holds18_10 0 1342 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_8 2474 1527) (Block.part data18_9 0 1950))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2474 1527 (by decide +kernel)) (Block.ok.part holds18_9 0 1950 (by decide +kernel)))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_7 2848 1153) (Block.part data18_8 0 2474))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2848 1153 (by decide +kernel)) (Block.ok.part holds18_8 0 2474 (by decide +kernel)))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 3091 910) (Block.part data18_7 0 2848))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 3091 910 (by decide +kernel)) (Block.ok.part holds18_7 0 2848 (by decide +kernel)))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 3292 709) (Block.part data18_6 0 3091))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 3292 709 (by decide +kernel)) (Block.ok.part holds18_6 0 3091 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 3390 611) (Block.part data18_5 0 3292))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3390 611 (by decide +kernel)) (Block.ok.part holds18_5 0 3292 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 3617 384) (Block.part data18_4 0 3390))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3617 384 (by decide +kernel)) (Block.ok.part holds18_4 0 3390 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 3764 237) (Block.part data18_3 0 3617))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 3764 237 (by decide +kernel)) (Block.ok.part holds18_3 0 3617 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 3834 167) (Block.part data18_2 0 3764))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 3834 167 (by decide +kernel)) (Block.ok.part holds18_2 0 3764 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3941 59) (Block.part data18_1 0 3834))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3941 59 (by decide +kernel)) (Block.ok.part holds18_1 0 3834 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3941)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3941 (by decide +kernel))

theorem holds16_42 : Block.ok 20 data16_42 :=
  Block.pass (b := (Block.add (Block.part data17_44 3480 544) data17_45)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_44 3480 544 (by decide +kernel)) holds17_45)

theorem holds16_41 : Block.ok 20 data16_41 :=
  Block.pass (b := (Block.add (Block.part data17_43 2986 1037) (Block.part data17_44 0 3480))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_43 2986 1037 (by decide +kernel)) (Block.ok.part holds17_44 0 3480 (by decide +kernel)))

theorem holds16_40 : Block.ok 20 data16_40 :=
  Block.pass (b := (Block.add (Block.part data17_42 2492 1532) (Block.part data17_43 0 2986))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_42 2492 1532 (by decide +kernel)) (Block.ok.part holds17_43 0 2986 (by decide +kernel)))

theorem holds16_39 : Block.ok 20 data16_39 :=
  Block.pass (b := (Block.add (Block.part data17_41 1994 2030) (Block.part data17_42 0 2492))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_41 1994 2030 (by decide +kernel)) (Block.ok.part holds17_42 0 2492 (by decide +kernel)))

theorem holds16_38 : Block.ok 20 data16_38 :=
  Block.pass (b := (Block.add (Block.part data17_40 1586 2437) (Block.part data17_41 0 1994))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_40 1586 2437 (by decide +kernel)) (Block.ok.part holds17_41 0 1994 (by decide +kernel)))

theorem holds16_37 : Block.ok 20 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_39 1251 2773) (Block.part data17_40 0 1586))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 1251 2773 (by decide +kernel)) (Block.ok.part holds17_40 0 1586 (by decide +kernel)))

theorem holds16_36 : Block.ok 20 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_38 790 3234) (Block.part data17_39 0 1251))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 790 3234 (by decide +kernel)) (Block.ok.part holds17_39 0 1251 (by decide +kernel)))

theorem holds16_35 : Block.ok 20 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_37 310 3713) (Block.part data17_38 0 790))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 310 3713 (by decide +kernel)) (Block.ok.part holds17_38 0 790 (by decide +kernel)))

theorem holds16_34 : Block.ok 20 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_35 3975 49) (Block.add data17_36 (Block.part data17_37 0 310)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 3975 49 (by decide +kernel)) (Block.ok.add holds17_36 (Block.ok.part holds17_37 0 310 (by decide +kernel))))

theorem holds16_33 : Block.ok 20 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_34 3702 321) (Block.part data17_35 0 3975))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 3702 321 (by decide +kernel)) (Block.ok.part holds17_35 0 3975 (by decide +kernel)))

theorem holds16_32 : Block.ok 20 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_33 3394 630) (Block.part data17_34 0 3702))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 3394 630 (by decide +kernel)) (Block.ok.part holds17_34 0 3702 (by decide +kernel)))

theorem holds16_31 : Block.ok 20 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_32 2969 1055) (Block.part data17_33 0 3394))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 2969 1055 (by decide +kernel)) (Block.ok.part holds17_33 0 3394 (by decide +kernel)))

theorem holds16_30 : Block.ok 20 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_31 2481 1542) (Block.part data17_32 0 2969))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 2481 1542 (by decide +kernel)) (Block.ok.part holds17_32 0 2969 (by decide +kernel)))

theorem holds16_29 : Block.ok 20 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_30 2090 1934) (Block.part data17_31 0 2481))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 2090 1934 (by decide +kernel)) (Block.ok.part holds17_31 0 2481 (by decide +kernel)))

theorem holds16_28 : Block.ok 20 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_29 1762 2262) (Block.part data17_30 0 2090))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 1762 2262 (by decide +kernel)) (Block.ok.part holds17_30 0 2090 (by decide +kernel)))

theorem holds16_27 : Block.ok 20 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_28 1408 2615) (Block.part data17_29 0 1762))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 1408 2615 (by decide +kernel)) (Block.ok.part holds17_29 0 1762 (by decide +kernel)))

theorem holds16_26 : Block.ok 20 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_27 1038 2986) (Block.part data17_28 0 1408))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 1038 2986 (by decide +kernel)) (Block.ok.part holds17_28 0 1408 (by decide +kernel)))

theorem holds16_25 : Block.ok 20 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_26 669 3355) (Block.part data17_27 0 1038))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 669 3355 (by decide +kernel)) (Block.ok.part holds17_27 0 1038 (by decide +kernel)))

theorem holds16_24 : Block.ok 20 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_25 232 3791) (Block.part data17_26 0 669))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 232 3791 (by decide +kernel)) (Block.ok.part holds17_26 0 669 (by decide +kernel)))

theorem holds16_23 : Block.ok 20 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_23 3839 184) (Block.add data17_24 (Block.part data17_25 0 232)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 3839 184 (by decide +kernel)) (Block.ok.add holds17_24 (Block.ok.part holds17_25 0 232 (by decide +kernel))))

theorem holds16_22 : Block.ok 20 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_22 3346 678) (Block.part data17_23 0 3839))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 3346 678 (by decide +kernel)) (Block.ok.part holds17_23 0 3839 (by decide +kernel)))
