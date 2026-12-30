module

public import PeakReview.Proofs.Edge16S105.Part00062

/-! Terminal root 16. The kernel checks every transition on 167,290 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S105
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_28 1541 2419) (Block.part data19_29 0 2336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 1541 2419 (by decide +kernel)) (Block.ok.part holds19_29 0 2336 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_27 617 3342) (Block.part data19_28 0 1541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 617 3342 (by decide +kernel)) (Block.ok.part holds19_28 0 1541 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_25 3527 432) (Block.add data19_26 (Block.part data19_27 0 617)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 3527 432 (by decide +kernel)) (Block.ok.add holds19_26 (Block.ok.part holds19_27 0 617 (by decide +kernel))))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_24 2607 1353) (Block.part data19_25 0 3527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 2607 1353 (by decide +kernel)) (Block.ok.part holds19_25 0 3527 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_23 1691 2269) (Block.part data19_24 0 2607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 1691 2269 (by decide +kernel)) (Block.ok.part holds19_24 0 2607 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_22 723 3236) (Block.part data19_23 0 1691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 723 3236 (by decide +kernel)) (Block.ok.part holds19_23 0 1691 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_20 3736 223) (Block.add data19_21 (Block.part data19_22 0 723)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 3736 223 (by decide +kernel)) (Block.ok.add holds19_21 (Block.ok.part holds19_22 0 723 (by decide +kernel))))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_19 2744 1216) (Block.part data19_20 0 3736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 2744 1216 (by decide +kernel)) (Block.ok.part holds19_20 0 3736 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_18 1740 2219) (Block.part data19_19 0 2744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 1740 2219 (by decide +kernel)) (Block.ok.part holds19_19 0 2744 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_17 553 3407) (Block.part data19_18 0 1740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 553 3407 (by decide +kernel)) (Block.ok.part holds19_18 0 1740 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_15 3225 735) (Block.add data19_16 (Block.part data19_17 0 553)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 3225 735 (by decide +kernel)) (Block.ok.add holds19_16 (Block.ok.part holds19_17 0 553 (by decide +kernel))))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_14 2063 1896) (Block.part data19_15 0 3225))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2063 1896 (by decide +kernel)) (Block.ok.part holds19_15 0 3225 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_13 867 3093) (Block.part data19_14 0 2063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 867 3093 (by decide +kernel)) (Block.ok.part holds19_14 0 2063 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_11 3568 392) (Block.add data19_12 (Block.part data19_13 0 867)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 3568 392 (by decide +kernel)) (Block.ok.add holds19_12 (Block.ok.part holds19_13 0 867 (by decide +kernel))))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_10 2267 1692) (Block.part data19_11 0 3568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 2267 1692 (by decide +kernel)) (Block.ok.part holds19_11 0 3568 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_9 1111 2849) (Block.part data19_10 0 2267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 1111 2849 (by decide +kernel)) (Block.ok.part holds19_10 0 2267 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_7 3870 90) (Block.add data19_8 (Block.part data19_9 0 1111)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3870 90 (by decide +kernel)) (Block.ok.add holds19_8 (Block.ok.part holds19_9 0 1111 (by decide +kernel))))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_6 2601 1358) (Block.part data19_7 0 3870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 2601 1358 (by decide +kernel)) (Block.ok.part holds19_7 0 3870 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_5 1334 2626) (Block.part data19_6 0 2601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1334 2626 (by decide +kernel)) (Block.ok.part holds19_6 0 2601 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 3918 42) (Block.add data19_4 (Block.part data19_5 0 1334)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3918 42 (by decide +kernel)) (Block.ok.add holds19_4 (Block.ok.part holds19_5 0 1334 (by decide +kernel))))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 2590 1369) (Block.part data19_3 0 3918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2590 1369 (by decide +kernel)) (Block.ok.part holds19_3 0 3918 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 1291 2669) (Block.part data19_2 0 2590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1291 2669 (by decide +kernel)) (Block.ok.part holds19_2 0 2590 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 1291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 1291 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_39 3825 204) data18_40)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 3825 204 (by decide +kernel)) holds18_40)

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_38 3480 548) (Block.part data18_39 0 3825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 3480 548 (by decide +kernel)) (Block.ok.part holds18_39 0 3825 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_37 3050 979) (Block.part data18_38 0 3480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 3050 979 (by decide +kernel)) (Block.ok.part holds18_38 0 3480 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_36 2542 1486) (Block.part data18_37 0 3050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 2542 1486 (by decide +kernel)) (Block.ok.part holds18_37 0 3050 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_35 1878 2151) (Block.part data18_36 0 2542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 1878 2151 (by decide +kernel)) (Block.ok.part holds18_36 0 2542 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_34 1010 3018) (Block.part data18_35 0 1878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 1010 3018 (by decide +kernel)) (Block.ok.part holds18_35 0 1878 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_33 119 3910) (Block.part data18_34 0 1010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 119 3910 (by decide +kernel)) (Block.ok.part holds18_34 0 1010 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_31 3223 806) (Block.add data18_32 (Block.part data18_33 0 119)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 3223 806 (by decide +kernel)) (Block.ok.add holds18_32 (Block.ok.part holds18_33 0 119 (by decide +kernel))))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_30 2219 1809) (Block.part data18_31 0 3223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 2219 1809 (by decide +kernel)) (Block.ok.part holds18_31 0 3223 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_29 1170 2859) (Block.part data18_30 0 2219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 1170 2859 (by decide +kernel)) (Block.ok.part holds18_30 0 2219 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_28 56 3972) (Block.part data18_29 0 1170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 56 3972 (by decide +kernel)) (Block.ok.part holds18_29 0 1170 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_26 2958 1070) (Block.add data18_27 (Block.part data18_28 0 56)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 2958 1070 (by decide +kernel)) (Block.ok.add holds18_27 (Block.ok.part holds18_28 0 56 (by decide +kernel))))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_25 1895 2134) (Block.part data18_26 0 2958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 1895 2134 (by decide +kernel)) (Block.ok.part holds18_26 0 2958 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_24 576 3452) (Block.part data18_25 0 1895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 576 3452 (by decide +kernel)) (Block.ok.part holds18_25 0 1895 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_22 3336 692) (Block.add data18_23 (Block.part data18_24 0 576)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 3336 692 (by decide +kernel)) (Block.ok.add holds18_23 (Block.ok.part holds18_24 0 576 (by decide +kernel))))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_21 2097 1932) (Block.part data18_22 0 3336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 2097 1932 (by decide +kernel)) (Block.ok.part holds18_22 0 3336 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_20 740 3288) (Block.part data18_21 0 2097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 740 3288 (by decide +kernel)) (Block.ok.part holds18_21 0 2097 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_18 3490 538) (Block.add data18_19 (Block.part data18_20 0 740)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 3490 538 (by decide +kernel)) (Block.ok.add holds18_19 (Block.ok.part holds18_20 0 740 (by decide +kernel))))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_17 2252 1777) (Block.part data18_18 0 3490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2252 1777 (by decide +kernel)) (Block.ok.part holds18_18 0 3490 (by decide +kernel)))
