module

public import PeakReview.Proofs.Edge16S048.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,046 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S048
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds27_37 : Block.ok 16 data27_37 :=
  Block.pass (b := (Block.part data28_37 1923 1822)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_37 1923 1822 (by decide +kernel))

theorem holds27_36 : Block.ok 16 data27_36 :=
  Block.pass (b := (Block.part data28_37 31 1892)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_37 31 1892 (by decide +kernel))

theorem holds27_35 : Block.ok 16 data27_35 :=
  Block.pass (b := (Block.add (Block.part data28_36 2139 1830) (Block.part data28_37 0 31))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_36 2139 1830 (by decide +kernel)) (Block.ok.part holds28_37 0 31 (by decide +kernel)))

theorem holds27_34 : Block.ok 16 data27_34 :=
  Block.pass (b := (Block.part data28_36 349 1790)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_36 349 1790 (by decide +kernel))

theorem holds27_33 : Block.ok 16 data27_33 :=
  Block.pass (b := (Block.add (Block.part data28_35 2374 1596) (Block.part data28_36 0 349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_35 2374 1596 (by decide +kernel)) (Block.ok.part holds28_36 0 349 (by decide +kernel)))

theorem holds27_32 : Block.ok 16 data27_32 :=
  Block.pass (b := (Block.add (Block.part data28_34 3934 35) (Block.part data28_35 0 2374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_34 3934 35 (by decide +kernel)) (Block.ok.part holds28_35 0 2374 (by decide +kernel)))

theorem holds27_31 : Block.ok 16 data27_31 :=
  Block.pass (b := (Block.part data28_34 1231 2703)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_34 1231 2703 (by decide +kernel))

theorem holds27_30 : Block.ok 16 data27_30 :=
  Block.pass (b := (Block.add (Block.part data28_33 2313 1656) (Block.part data28_34 0 1231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_33 2313 1656 (by decide +kernel)) (Block.ok.part holds28_34 0 1231 (by decide +kernel)))

theorem holds27_29 : Block.ok 16 data27_29 :=
  Block.pass (b := (Block.add (Block.part data28_32 3491 478) (Block.part data28_33 0 2313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_32 3491 478 (by decide +kernel)) (Block.ok.part holds28_33 0 2313 (by decide +kernel)))

theorem holds27_28 : Block.ok 16 data27_28 :=
  Block.pass (b := (Block.part data28_32 1083 2408)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_32 1083 2408 (by decide +kernel))

theorem holds27_27 : Block.ok 16 data27_27 :=
  Block.pass (b := (Block.add (Block.part data28_31 1571 2399) (Block.part data28_32 0 1083))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_31 1571 2399 (by decide +kernel)) (Block.ok.part holds28_32 0 1083 (by decide +kernel)))

theorem holds27_26 : Block.ok 16 data27_26 :=
  Block.pass (b := (Block.add (Block.part data28_30 1162 2807) (Block.part data28_31 0 1571))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_30 1162 2807 (by decide +kernel)) (Block.ok.part holds28_31 0 1571 (by decide +kernel)))

theorem holds27_25 : Block.ok 16 data27_25 :=
  Block.pass (b := (Block.add (Block.part data28_29 483 3486) (Block.part data28_30 0 1162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_29 483 3486 (by decide +kernel)) (Block.ok.part holds28_30 0 1162 (by decide +kernel)))

theorem holds27_24 : Block.ok 16 data27_24 :=
  Block.pass (b := (Block.add (Block.part data28_27 3786 184) (Block.add data28_28 (Block.part data28_29 0 483)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_27 3786 184 (by decide +kernel)) (Block.ok.add holds28_28 (Block.ok.part holds28_29 0 483 (by decide +kernel))))

theorem holds27_23 : Block.ok 16 data27_23 :=
  Block.pass (b := (Block.add (Block.part data28_26 3199 770) (Block.part data28_27 0 3786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_26 3199 770 (by decide +kernel)) (Block.ok.part holds28_27 0 3786 (by decide +kernel)))

theorem holds27_22 : Block.ok 16 data27_22 :=
  Block.pass (b := (Block.add (Block.part data28_25 2495 1474) (Block.part data28_26 0 3199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_25 2495 1474 (by decide +kernel)) (Block.ok.part holds28_26 0 3199 (by decide +kernel)))

theorem holds27_21 : Block.ok 16 data27_21 :=
  Block.pass (b := (Block.add (Block.part data28_24 1872 2097) (Block.part data28_25 0 2495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_24 1872 2097 (by decide +kernel)) (Block.ok.part holds28_25 0 2495 (by decide +kernel)))

theorem holds27_20 : Block.ok 16 data27_20 :=
  Block.pass (b := (Block.add (Block.part data28_23 1136 2834) (Block.part data28_24 0 1872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_23 1136 2834 (by decide +kernel)) (Block.ok.part holds28_24 0 1872 (by decide +kernel)))

theorem holds27_19 : Block.ok 16 data27_19 :=
  Block.pass (b := (Block.add (Block.part data28_22 339 3630) (Block.part data28_23 0 1136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_22 339 3630 (by decide +kernel)) (Block.ok.part holds28_23 0 1136 (by decide +kernel)))

theorem holds27_18 : Block.ok 16 data27_18 :=
  Block.pass (b := (Block.add (Block.part data28_20 3459 510) (Block.add data28_21 (Block.part data28_22 0 339)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_20 3459 510 (by decide +kernel)) (Block.ok.add holds28_21 (Block.ok.part holds28_22 0 339 (by decide +kernel))))

theorem holds27_17 : Block.ok 16 data27_17 :=
  Block.pass (b := (Block.add (Block.part data28_19 2724 1246) (Block.part data28_20 0 3459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_19 2724 1246 (by decide +kernel)) (Block.ok.part holds28_20 0 3459 (by decide +kernel)))

theorem holds27_16 : Block.ok 16 data27_16 :=
  Block.pass (b := (Block.add (Block.part data28_18 2082 1887) (Block.part data28_19 0 2724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_18 2082 1887 (by decide +kernel)) (Block.ok.part holds28_19 0 2724 (by decide +kernel)))

theorem holds27_15 : Block.ok 16 data27_15 :=
  Block.pass (b := (Block.add (Block.part data28_17 1315 2654) (Block.part data28_18 0 2082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_17 1315 2654 (by decide +kernel)) (Block.ok.part holds28_18 0 2082 (by decide +kernel)))

theorem holds27_14 : Block.ok 16 data27_14 :=
  Block.pass (b := (Block.add (Block.part data28_16 531 3438) (Block.part data28_17 0 1315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_16 531 3438 (by decide +kernel)) (Block.ok.part holds28_17 0 1315 (by decide +kernel)))

theorem holds27_13 : Block.ok 16 data27_13 :=
  Block.pass (b := (Block.add (Block.part data28_14 3789 180) (Block.add data28_15 (Block.part data28_16 0 531)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_14 3789 180 (by decide +kernel)) (Block.ok.add holds28_15 (Block.ok.part holds28_16 0 531 (by decide +kernel))))

theorem holds27_12 : Block.ok 16 data27_12 :=
  Block.pass (b := (Block.add (Block.part data28_13 3137 832) (Block.part data28_14 0 3789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_13 3137 832 (by decide +kernel)) (Block.ok.part holds28_14 0 3789 (by decide +kernel)))

theorem holds27_11 : Block.ok 16 data27_11 :=
  Block.pass (b := (Block.add (Block.part data28_12 2271 1698) (Block.part data28_13 0 3137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_12 2271 1698 (by decide +kernel)) (Block.ok.part holds28_13 0 3137 (by decide +kernel)))

theorem holds27_10 : Block.ok 16 data27_10 :=
  Block.pass (b := (Block.add (Block.part data28_11 1454 2516) (Block.part data28_12 0 2271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_11 1454 2516 (by decide +kernel)) (Block.ok.part holds28_12 0 2271 (by decide +kernel)))

theorem holds27_9 : Block.ok 16 data27_9 :=
  Block.pass (b := (Block.add (Block.part data28_10 487 3482) (Block.part data28_11 0 1454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_10 487 3482 (by decide +kernel)) (Block.ok.part holds28_11 0 1454 (by decide +kernel)))

theorem holds27_8 : Block.ok 16 data27_8 :=
  Block.pass (b := (Block.add (Block.part data28_8 3659 310) (Block.add data28_9 (Block.part data28_10 0 487)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_8 3659 310 (by decide +kernel)) (Block.ok.add holds28_9 (Block.ok.part holds28_10 0 487 (by decide +kernel))))

theorem holds27_7 : Block.ok 16 data27_7 :=
  Block.pass (b := (Block.add (Block.part data28_7 2755 1215) (Block.part data28_8 0 3659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_7 2755 1215 (by decide +kernel)) (Block.ok.part holds28_8 0 3659 (by decide +kernel)))

theorem holds27_6 : Block.ok 16 data27_6 :=
  Block.pass (b := (Block.add (Block.part data28_6 2036 1933) (Block.part data28_7 0 2755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_6 2036 1933 (by decide +kernel)) (Block.ok.part holds28_7 0 2755 (by decide +kernel)))

theorem holds27_5 : Block.ok 16 data27_5 :=
  Block.pass (b := (Block.add (Block.part data28_5 1486 2483) (Block.part data28_6 0 2036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_5 1486 2483 (by decide +kernel)) (Block.ok.part holds28_6 0 2036 (by decide +kernel)))

theorem holds27_4 : Block.ok 16 data27_4 :=
  Block.pass (b := (Block.add (Block.part data28_4 1041 2928) (Block.part data28_5 0 1486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_4 1041 2928 (by decide +kernel)) (Block.ok.part holds28_5 0 1486 (by decide +kernel)))

theorem holds27_3 : Block.ok 16 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_3 697 3273) (Block.part data28_4 0 1041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_3 697 3273 (by decide +kernel)) (Block.ok.part holds28_4 0 1041 (by decide +kernel)))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_2 318 3651) (Block.part data28_3 0 697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 318 3651 (by decide +kernel)) (Block.ok.part holds28_3 0 697 (by decide +kernel)))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_1 91 3878) (Block.part data28_2 0 318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 91 3878 (by decide +kernel)) (Block.ok.part holds28_2 0 318 (by decide +kernel)))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.add data28_0 (Block.part data28_1 0 91))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds28_0 (Block.ok.part holds28_1 0 91 (by decide +kernel)))

theorem holds26_37 : Block.ok 16 data26_37 :=
  Block.pass (b := (Block.part data27_40 684 3272)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_40 684 3272 (by decide +kernel))

theorem holds26_36 : Block.ok 16 data26_36 :=
  Block.pass (b := (Block.add (Block.part data27_39 1911 2045) (Block.part data27_40 0 684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_39 1911 2045 (by decide +kernel)) (Block.ok.part holds27_40 0 684 (by decide +kernel)))

theorem holds26_35 : Block.ok 16 data26_35 :=
  Block.pass (b := (Block.add (Block.part data27_38 3073 883) (Block.part data27_39 0 1911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_38 3073 883 (by decide +kernel)) (Block.ok.part holds27_39 0 1911 (by decide +kernel)))

theorem holds26_34 : Block.ok 16 data26_34 :=
  Block.pass (b := (Block.part data27_38 84 2989)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_38 84 2989 (by decide +kernel))
