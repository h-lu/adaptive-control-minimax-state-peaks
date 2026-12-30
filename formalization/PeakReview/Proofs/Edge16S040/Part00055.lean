module

public import PeakReview.Proofs.Edge16S040.Part00048

/-! Terminal root 16. The kernel checks every transition on 165,297 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S040
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_14 667 3356) (Block.part data19_15 0 761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 667 3356 (by decide +kernel)) (Block.ok.part holds19_15 0 761 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_13 591 3432) (Block.part data19_14 0 667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 591 3432 (by decide +kernel)) (Block.ok.part holds19_14 0 667 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_12 448 3575) (Block.part data19_13 0 591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 448 3575 (by decide +kernel)) (Block.ok.part holds19_13 0 591 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_11 249 3774) (Block.part data19_12 0 448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 249 3774 (by decide +kernel)) (Block.ok.part holds19_12 0 448 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_10 34 3989) (Block.part data19_11 0 249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 34 3989 (by decide +kernel)) (Block.ok.part holds19_11 0 249 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_8 3991 32) (Block.add data19_9 (Block.part data19_10 0 34)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3991 32 (by decide +kernel)) (Block.ok.add holds19_9 (Block.ok.part holds19_10 0 34 (by decide +kernel))))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_7 3969 54) (Block.part data19_8 0 3991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3969 54 (by decide +kernel)) (Block.ok.part holds19_8 0 3991 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_6 3980 43) (Block.part data19_7 0 3969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3980 43 (by decide +kernel)) (Block.ok.part holds19_7 0 3969 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_5 3972 51) (Block.part data19_6 0 3980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3972 51 (by decide +kernel)) (Block.ok.part holds19_6 0 3980 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.part data19_5 75 3897)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_5 75 3897 (by decide +kernel))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 108 3915) (Block.part data19_5 0 75))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 108 3915 (by decide +kernel)) (Block.ok.part holds19_5 0 75 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 152 3871) (Block.part data19_4 0 108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 152 3871 (by decide +kernel)) (Block.ok.part holds19_4 0 108 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 53 3970) (Block.part data19_3 0 152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 53 3970 (by decide +kernel)) (Block.ok.part holds19_3 0 152 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 84 3939) (Block.part data19_2 0 53))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 84 3939 (by decide +kernel)) (Block.ok.part holds19_2 0 53 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 84))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 84 (by decide +kernel)))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_41 3652 296) data18_42)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 3652 296 (by decide +kernel)) holds18_42)

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_40 3324 624) (Block.part data18_41 0 3652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 3324 624 (by decide +kernel)) (Block.ok.part holds18_41 0 3652 (by decide +kernel)))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_39 2985 962) (Block.part data18_40 0 3324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 2985 962 (by decide +kernel)) (Block.ok.part holds18_40 0 3324 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_38 2602 1346) (Block.part data18_39 0 2985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 2602 1346 (by decide +kernel)) (Block.ok.part holds18_39 0 2985 (by decide +kernel)))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_37 2131 1817) (Block.part data18_38 0 2602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 2131 1817 (by decide +kernel)) (Block.ok.part holds18_38 0 2602 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_36 1574 2374) (Block.part data18_37 0 2131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 1574 2374 (by decide +kernel)) (Block.ok.part holds18_37 0 2131 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_35 1132 2815) (Block.part data18_36 0 1574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 1132 2815 (by decide +kernel)) (Block.ok.part holds18_36 0 1574 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_34 614 3334) (Block.part data18_35 0 1132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 614 3334 (by decide +kernel)) (Block.ok.part holds18_35 0 1132 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_33 12 3936) (Block.part data18_34 0 614))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 12 3936 (by decide +kernel)) (Block.ok.part holds18_34 0 614 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_31 3303 645) (Block.add data18_32 (Block.part data18_33 0 12)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 3303 645 (by decide +kernel)) (Block.ok.add holds18_32 (Block.ok.part holds18_33 0 12 (by decide +kernel))))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_30 2560 1388) (Block.part data18_31 0 3303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 2560 1388 (by decide +kernel)) (Block.ok.part holds18_31 0 3303 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_29 1865 2083) (Block.part data18_30 0 2560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 1865 2083 (by decide +kernel)) (Block.ok.part holds18_30 0 2560 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_28 1098 2849) (Block.part data18_29 0 1865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 1098 2849 (by decide +kernel)) (Block.ok.part holds18_29 0 1865 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_27 352 3596) (Block.part data18_28 0 1098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 352 3596 (by decide +kernel)) (Block.ok.part holds18_28 0 1098 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_25 3473 474) (Block.add data18_26 (Block.part data18_27 0 352)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 3473 474 (by decide +kernel)) (Block.ok.add holds18_26 (Block.ok.part holds18_27 0 352 (by decide +kernel))))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_24 2691 1257) (Block.part data18_25 0 3473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 2691 1257 (by decide +kernel)) (Block.ok.part holds18_25 0 3473 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_23 2054 1894) (Block.part data18_24 0 2691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 2054 1894 (by decide +kernel)) (Block.ok.part holds18_24 0 2691 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_22 1357 2591) (Block.part data18_23 0 2054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 1357 2591 (by decide +kernel)) (Block.ok.part holds18_23 0 2054 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_21 634 3313) (Block.part data18_22 0 1357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 634 3313 (by decide +kernel)) (Block.ok.part holds18_22 0 1357 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_19 3889 59) (Block.add data18_20 (Block.part data18_21 0 634)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 3889 59 (by decide +kernel)) (Block.ok.add holds18_20 (Block.ok.part holds18_21 0 634 (by decide +kernel))))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_18 3186 762) (Block.part data18_19 0 3889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 3186 762 (by decide +kernel)) (Block.ok.part holds18_19 0 3889 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_17 2413 1534) (Block.part data18_18 0 3186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2413 1534 (by decide +kernel)) (Block.ok.part holds18_18 0 3186 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_16 1535 2413) (Block.part data18_17 0 2413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 1535 2413 (by decide +kernel)) (Block.ok.part holds18_17 0 2413 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_15 959 2989) (Block.part data18_16 0 1535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 959 2989 (by decide +kernel)) (Block.ok.part holds18_16 0 1535 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_14 292 3655) (Block.part data18_15 0 959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 292 3655 (by decide +kernel)) (Block.ok.part holds18_15 0 959 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_12 3616 332) (Block.add data18_13 (Block.part data18_14 0 292)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 3616 332 (by decide +kernel)) (Block.ok.add holds18_13 (Block.ok.part holds18_14 0 292 (by decide +kernel))))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_11 2995 953) (Block.part data18_12 0 3616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 2995 953 (by decide +kernel)) (Block.ok.part holds18_12 0 3616 (by decide +kernel)))
