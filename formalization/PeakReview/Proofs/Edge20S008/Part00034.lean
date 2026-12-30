module

public import PeakReview.Proofs.Edge20S008.Part00027

/-! Terminal root 20. The kernel checks every transition on 168,607 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_13 3339 615) (Block.part data19_14 0 2495))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 3339 615 (by decide +kernel)) (Block.ok.part holds19_14 0 2495 (by decide +kernel)))

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.part data19_13 198 3141)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_13 198 3141 (by decide +kernel))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_12 907 3048) (Block.part data19_13 0 198))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 907 3048 (by decide +kernel)) (Block.ok.part holds19_13 0 198 (by decide +kernel)))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_11 1569 2386) (Block.part data19_12 0 907))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1569 2386 (by decide +kernel)) (Block.ok.part holds19_12 0 907 (by decide +kernel)))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_10 2038 1917) (Block.part data19_11 0 1569))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 2038 1917 (by decide +kernel)) (Block.ok.part holds19_11 0 1569 (by decide +kernel)))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_9 2771 1184) (Block.part data19_10 0 2038))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 2771 1184 (by decide +kernel)) (Block.ok.part holds19_10 0 2038 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_8 3498 456) (Block.part data19_9 0 2771))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3498 456 (by decide +kernel)) (Block.ok.part holds19_9 0 2771 (by decide +kernel)))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.part data19_8 276 3222)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_8 276 3222 (by decide +kernel))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_7 758 3197) (Block.part data19_8 0 276))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 758 3197 (by decide +kernel)) (Block.ok.part holds19_8 0 276 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_6 1215 2740) (Block.part data19_7 0 758))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 1215 2740 (by decide +kernel)) (Block.ok.part holds19_7 0 758 (by decide +kernel)))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_5 1519 2436) (Block.part data19_6 0 1215))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1519 2436 (by decide +kernel)) (Block.ok.part holds19_6 0 1215 (by decide +kernel)))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 1833 2121) (Block.part data19_5 0 1519))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1833 2121 (by decide +kernel)) (Block.ok.part holds19_5 0 1519 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 2272 1683) (Block.part data19_4 0 1833))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2272 1683 (by decide +kernel)) (Block.ok.part holds19_4 0 1833 (by decide +kernel)))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 2651 1304) (Block.part data19_3 0 2272))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2651 1304 (by decide +kernel)) (Block.ok.part holds19_3 0 2272 (by decide +kernel)))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 3125 830) (Block.part data19_2 0 2651))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3125 830 (by decide +kernel)) (Block.ok.part holds19_2 0 2651 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3636 318) (Block.part data19_1 0 3125))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3636 318 (by decide +kernel)) (Block.ok.part holds19_1 0 3125 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3636)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3636 (by decide +kernel))

theorem holds17_45 : Block.ok 20 data17_45 :=
  Block.pass (b := (Block.part data18_43 74 3927)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_43 74 3927 (by decide +kernel))

theorem holds17_44 : Block.ok 20 data17_44 :=
  Block.pass (b := (Block.add (Block.part data18_41 3973 28) (Block.add data18_42 (Block.part data18_43 0 74)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 3973 28 (by decide +kernel)) (Block.ok.add holds18_42 (Block.ok.part holds18_43 0 74 (by decide +kernel))))

theorem holds17_43 : Block.ok 20 data17_43 :=
  Block.pass (b := (Block.add (Block.part data18_40 3894 107) (Block.part data18_41 0 3973))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 3894 107 (by decide +kernel)) (Block.ok.part holds18_41 0 3973 (by decide +kernel)))

theorem holds17_42 : Block.ok 20 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_39 3935 66) (Block.part data18_40 0 3894))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 3935 66 (by decide +kernel)) (Block.ok.part holds18_40 0 3894 (by decide +kernel)))

theorem holds17_41 : Block.ok 20 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_38 3932 69) (Block.part data18_39 0 3935))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 3932 69 (by decide +kernel)) (Block.ok.part holds18_39 0 3935 (by decide +kernel)))

theorem holds17_40 : Block.ok 20 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_37 3926 75) (Block.part data18_38 0 3932))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 3926 75 (by decide +kernel)) (Block.ok.part holds18_38 0 3932 (by decide +kernel)))

theorem holds17_39 : Block.ok 20 data17_39 :=
  Block.pass (b := (Block.part data18_37 5 3921)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_37 5 3921 (by decide +kernel))

theorem holds17_38 : Block.ok 20 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_35 3961 40) (Block.add data18_36 (Block.part data18_37 0 5)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 3961 40 (by decide +kernel)) (Block.ok.add holds18_36 (Block.ok.part holds18_37 0 5 (by decide +kernel))))

theorem holds17_37 : Block.ok 20 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_34 3942 59) (Block.part data18_35 0 3961))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 3942 59 (by decide +kernel)) (Block.ok.part holds18_35 0 3961 (by decide +kernel)))

theorem holds17_36 : Block.ok 20 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_33 3928 73) (Block.part data18_34 0 3942))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 3928 73 (by decide +kernel)) (Block.ok.part holds18_34 0 3942 (by decide +kernel)))

theorem holds17_35 : Block.ok 20 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_32 3830 171) (Block.part data18_33 0 3928))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 3830 171 (by decide +kernel)) (Block.ok.part holds18_33 0 3928 (by decide +kernel)))

theorem holds17_34 : Block.ok 20 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_31 3876 125) (Block.part data18_32 0 3830))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 3876 125 (by decide +kernel)) (Block.ok.part holds18_32 0 3830 (by decide +kernel)))

theorem holds17_33 : Block.ok 20 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_30 3818 183) (Block.part data18_31 0 3876))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 3818 183 (by decide +kernel)) (Block.ok.part holds18_31 0 3876 (by decide +kernel)))

theorem holds17_32 : Block.ok 20 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_29 3726 274) (Block.part data18_30 0 3818))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 3726 274 (by decide +kernel)) (Block.ok.part holds18_30 0 3818 (by decide +kernel)))

theorem holds17_31 : Block.ok 20 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_28 3668 333) (Block.part data18_29 0 3726))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 3668 333 (by decide +kernel)) (Block.ok.part holds18_29 0 3726 (by decide +kernel)))

theorem holds17_30 : Block.ok 20 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_27 3736 265) (Block.part data18_28 0 3668))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 3736 265 (by decide +kernel)) (Block.ok.part holds18_28 0 3668 (by decide +kernel)))

theorem holds17_29 : Block.ok 20 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_26 3831 170) (Block.part data18_27 0 3736))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 3831 170 (by decide +kernel)) (Block.ok.part holds18_27 0 3736 (by decide +kernel)))

theorem holds17_28 : Block.ok 20 data17_28 :=
  Block.pass (b := (Block.part data18_26 39 3792)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_26 39 3792 (by decide +kernel))

theorem holds17_27 : Block.ok 20 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_25 295 3706) (Block.part data18_26 0 39))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 295 3706 (by decide +kernel)) (Block.ok.part holds18_26 0 39 (by decide +kernel)))

theorem holds17_26 : Block.ok 20 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_24 406 3595) (Block.part data18_25 0 295))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 406 3595 (by decide +kernel)) (Block.ok.part holds18_25 0 295 (by decide +kernel)))

theorem holds17_25 : Block.ok 20 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_23 598 3403) (Block.part data18_24 0 406))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 598 3403 (by decide +kernel)) (Block.ok.part holds18_24 0 406 (by decide +kernel)))

theorem holds17_24 : Block.ok 20 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_22 862 3139) (Block.part data18_23 0 598))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 862 3139 (by decide +kernel)) (Block.ok.part holds18_23 0 598 (by decide +kernel)))

theorem holds17_23 : Block.ok 20 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_21 1143 2858) (Block.part data18_22 0 862))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 1143 2858 (by decide +kernel)) (Block.ok.part holds18_22 0 862 (by decide +kernel)))

theorem holds17_22 : Block.ok 20 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_20 1435 2566) (Block.part data18_21 0 1143))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 1435 2566 (by decide +kernel)) (Block.ok.part holds18_21 0 1143 (by decide +kernel)))

theorem holds17_21 : Block.ok 20 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_19 1871 2130) (Block.part data18_20 0 1435))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 1871 2130 (by decide +kernel)) (Block.ok.part holds18_20 0 1435 (by decide +kernel)))
