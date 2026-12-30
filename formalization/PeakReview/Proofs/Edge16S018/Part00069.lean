module

public import PeakReview.Proofs.Edge16S018.Part00062

/-! Terminal root 16. The kernel checks every transition on 166,316 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S018
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_13 3347 630) (Block.add data19_14 (Block.part data19_15 0 10)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 3347 630 (by decide +kernel)) (Block.ok.add holds19_14 (Block.ok.part holds19_15 0 10 (by decide +kernel))))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_12 2699 1277) (Block.part data19_13 0 3347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 2699 1277 (by decide +kernel)) (Block.ok.part holds19_13 0 3347 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_11 2115 1862) (Block.part data19_12 0 2699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 2115 1862 (by decide +kernel)) (Block.ok.part holds19_12 0 2699 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_10 1526 2450) (Block.part data19_11 0 2115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 1526 2450 (by decide +kernel)) (Block.ok.part holds19_11 0 2115 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_9 811 3165) (Block.part data19_10 0 1526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 811 3165 (by decide +kernel)) (Block.ok.part holds19_10 0 1526 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 3903 73) (Block.add data19_8 (Block.part data19_9 0 811)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3903 73 (by decide +kernel)) (Block.ok.add holds19_8 (Block.ok.part holds19_9 0 811 (by decide +kernel))))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 3127 850) (Block.part data19_7 0 3903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3127 850 (by decide +kernel)) (Block.ok.part holds19_7 0 3903 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 2464 1512) (Block.part data19_6 0 3127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 2464 1512 (by decide +kernel)) (Block.ok.part holds19_6 0 3127 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 2030 1947) (Block.part data19_5 0 2464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 2030 1947 (by decide +kernel)) (Block.ok.part holds19_5 0 2464 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 1466 2510) (Block.part data19_4 0 2030))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1466 2510 (by decide +kernel)) (Block.ok.part holds19_4 0 2030 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 881 3096) (Block.part data19_3 0 1466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 881 3096 (by decide +kernel)) (Block.ok.part holds19_3 0 1466 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 423 3553) (Block.part data19_2 0 881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 423 3553 (by decide +kernel)) (Block.ok.part holds19_2 0 881 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 423 (by decide +kernel)))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_45 2909 1072) data18_46)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 2909 1072 (by decide +kernel)) holds18_46)

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_44 1813 2169) (Block.part data18_45 0 2909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 1813 2169 (by decide +kernel)) (Block.ok.part holds18_45 0 2909 (by decide +kernel)))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_43 748 3233) (Block.part data18_44 0 1813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 748 3233 (by decide +kernel)) (Block.ok.part holds18_44 0 1813 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_41 3516 465) (Block.add data18_42 (Block.part data18_43 0 748)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 3516 465 (by decide +kernel)) (Block.ok.add holds18_42 (Block.ok.part holds18_43 0 748 (by decide +kernel))))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_40 2511 1471) (Block.part data18_41 0 3516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 2511 1471 (by decide +kernel)) (Block.ok.part holds18_41 0 3516 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_39 1476 2505) (Block.part data18_40 0 2511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 1476 2505 (by decide +kernel)) (Block.ok.part holds18_40 0 2511 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_38 378 3604) (Block.part data18_39 0 1476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 378 3604 (by decide +kernel)) (Block.ok.part holds18_39 0 1476 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_36 3272 709) (Block.add data18_37 (Block.part data18_38 0 378)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 3272 709 (by decide +kernel)) (Block.ok.add holds18_37 (Block.ok.part holds18_38 0 378 (by decide +kernel))))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_35 2309 1673) (Block.part data18_36 0 3272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 2309 1673 (by decide +kernel)) (Block.ok.part holds18_36 0 3272 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_34 1355 2626) (Block.part data18_35 0 2309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 1355 2626 (by decide +kernel)) (Block.ok.part holds18_35 0 2309 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_33 340 3642) (Block.part data18_34 0 1355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 340 3642 (by decide +kernel)) (Block.ok.part holds18_34 0 1355 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_31 3222 760) (Block.add data18_32 (Block.part data18_33 0 340)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 3222 760 (by decide +kernel)) (Block.ok.add holds18_32 (Block.ok.part holds18_33 0 340 (by decide +kernel))))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_30 2003 1978) (Block.part data18_31 0 3222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 2003 1978 (by decide +kernel)) (Block.ok.part holds18_31 0 3222 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_29 923 3059) (Block.part data18_30 0 2003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 923 3059 (by decide +kernel)) (Block.ok.part holds18_30 0 2003 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_27 3796 185) (Block.add data18_28 (Block.part data18_29 0 923)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 3796 185 (by decide +kernel)) (Block.ok.add holds18_28 (Block.ok.part holds18_29 0 923 (by decide +kernel))))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_26 2585 1397) (Block.part data18_27 0 3796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 2585 1397 (by decide +kernel)) (Block.ok.part holds18_27 0 3796 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_25 1275 2706) (Block.part data18_26 0 2585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 1275 2706 (by decide +kernel)) (Block.ok.part holds18_26 0 2585 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_24 270 3712) (Block.part data18_25 0 1275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 270 3712 (by decide +kernel)) (Block.ok.part holds18_25 0 1275 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_22 3085 897) (Block.add data18_23 (Block.part data18_24 0 270)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 3085 897 (by decide +kernel)) (Block.ok.add holds18_23 (Block.ok.part holds18_24 0 270 (by decide +kernel))))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_21 1869 2112) (Block.part data18_22 0 3085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 1869 2112 (by decide +kernel)) (Block.ok.part holds18_22 0 3085 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_20 797 3185) (Block.part data18_21 0 1869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 797 3185 (by decide +kernel)) (Block.ok.part holds18_21 0 1869 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_18 3649 332) (Block.add data18_19 (Block.part data18_20 0 797)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 3649 332 (by decide +kernel)) (Block.ok.add holds18_19 (Block.ok.part holds18_20 0 797 (by decide +kernel))))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_17 2581 1401) (Block.part data18_18 0 3649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2581 1401 (by decide +kernel)) (Block.ok.part holds18_18 0 3649 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_16 1468 2513) (Block.part data18_17 0 2581))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 1468 2513 (by decide +kernel)) (Block.ok.part holds18_17 0 2581 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_15 413 3569) (Block.part data18_16 0 1468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 413 3569 (by decide +kernel)) (Block.ok.part holds18_16 0 1468 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 3370 612) (Block.add data18_14 (Block.part data18_15 0 413)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3370 612 (by decide +kernel)) (Block.ok.add holds18_14 (Block.ok.part holds18_15 0 413 (by decide +kernel))))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 2283 1698) (Block.part data18_13 0 3370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2283 1698 (by decide +kernel)) (Block.ok.part holds18_13 0 3370 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 1279 2703) (Block.part data18_12 0 2283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 1279 2703 (by decide +kernel)) (Block.ok.part holds18_12 0 2283 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_10 289 3692) (Block.part data18_11 0 1279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 289 3692 (by decide +kernel)) (Block.ok.part holds18_11 0 1279 (by decide +kernel)))
