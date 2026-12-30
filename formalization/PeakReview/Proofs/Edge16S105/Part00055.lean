module

public import PeakReview.Proofs.Edge16S105.Part00048

/-! Terminal root 16. The kernel checks every transition on 167,037 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S105
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_15 2671 1276) (Block.part data21_16 0 2641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 2671 1276 (by decide +kernel)) (Block.ok.part holds21_16 0 2641 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_14 2637 1309) (Block.part data21_15 0 2671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 2637 1309 (by decide +kernel)) (Block.ok.part holds21_15 0 2671 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_13 2475 1472) (Block.part data21_14 0 2637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2475 1472 (by decide +kernel)) (Block.ok.part holds21_14 0 2637 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_12 2291 1655) (Block.part data21_13 0 2475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 2291 1655 (by decide +kernel)) (Block.ok.part holds21_13 0 2475 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_11 2128 1818) (Block.part data21_12 0 2291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2128 1818 (by decide +kernel)) (Block.ok.part holds21_12 0 2291 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_10 2033 1914) (Block.part data21_11 0 2128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2033 1914 (by decide +kernel)) (Block.ok.part holds21_11 0 2128 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_9 1970 1976) (Block.part data21_10 0 2033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 1970 1976 (by decide +kernel)) (Block.ok.part holds21_10 0 2033 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_8 1792 2155) (Block.part data21_9 0 1970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1792 2155 (by decide +kernel)) (Block.ok.part holds21_9 0 1970 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_7 1752 2194) (Block.part data21_8 0 1792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1752 2194 (by decide +kernel)) (Block.ok.part holds21_8 0 1792 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_6 1710 2237) (Block.part data21_7 0 1752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1710 2237 (by decide +kernel)) (Block.ok.part holds21_7 0 1752 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_5 1660 2286) (Block.part data21_6 0 1710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 1660 2286 (by decide +kernel)) (Block.ok.part holds21_6 0 1710 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_4 1574 2373) (Block.part data21_5 0 1660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1574 2373 (by decide +kernel)) (Block.ok.part holds21_5 0 1660 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_3 1359 2587) (Block.part data21_4 0 1574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1359 2587 (by decide +kernel)) (Block.ok.part holds21_4 0 1574 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_2 1025 2922) (Block.part data21_3 0 1359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1025 2922 (by decide +kernel)) (Block.ok.part holds21_3 0 1359 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 562 3384) (Block.part data21_2 0 1025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 562 3384 (by decide +kernel)) (Block.ok.part holds21_2 0 1025 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 562 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.part data20_50 1338 2668)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_50 1338 2668 (by decide +kernel))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_49 2554 1452) (Block.part data20_50 0 1338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 2554 1452 (by decide +kernel)) (Block.ok.part holds20_50 0 1338 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_48 3470 535) (Block.part data20_49 0 2554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 3470 535 (by decide +kernel)) (Block.ok.part holds20_49 0 2554 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.part data20_48 331 3139)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_48 331 3139 (by decide +kernel))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_47 1109 2897) (Block.part data20_48 0 331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 1109 2897 (by decide +kernel)) (Block.ok.part holds20_48 0 331 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_46 1790 2216) (Block.part data20_47 0 1109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 1790 2216 (by decide +kernel)) (Block.ok.part holds20_47 0 1109 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_45 2398 1607) (Block.part data20_46 0 1790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 2398 1607 (by decide +kernel)) (Block.ok.part holds20_46 0 1790 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_44 2836 1170) (Block.part data20_45 0 2398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 2836 1170 (by decide +kernel)) (Block.ok.part holds20_45 0 2398 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_43 3171 834) (Block.part data20_44 0 2836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 3171 834 (by decide +kernel)) (Block.ok.part holds20_44 0 2836 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_42 3437 569) (Block.part data20_43 0 3171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 3437 569 (by decide +kernel)) (Block.ok.part holds20_43 0 3171 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_41 3759 247) (Block.part data20_42 0 3437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 3759 247 (by decide +kernel)) (Block.ok.part holds20_42 0 3437 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_40 3980 25) (Block.part data20_41 0 3759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 3980 25 (by decide +kernel)) (Block.ok.part holds20_41 0 3759 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.part data20_40 56 3924)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_40 56 3924 (by decide +kernel))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_39 122 3884) (Block.part data20_40 0 56))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 122 3884 (by decide +kernel)) (Block.ok.part holds20_40 0 56 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_38 167 3838) (Block.part data20_39 0 122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 167 3838 (by decide +kernel)) (Block.ok.part holds20_39 0 122 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_37 213 3793) (Block.part data20_38 0 167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 213 3793 (by decide +kernel)) (Block.ok.part holds20_38 0 167 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_36 303 3703) (Block.part data20_37 0 213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 303 3703 (by decide +kernel)) (Block.ok.part holds20_37 0 213 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_35 359 3646) (Block.part data20_36 0 303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 359 3646 (by decide +kernel)) (Block.ok.part holds20_36 0 303 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_34 424 3582) (Block.part data20_35 0 359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 424 3582 (by decide +kernel)) (Block.ok.part holds20_35 0 359 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_33 530 3475) (Block.part data20_34 0 424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 530 3475 (by decide +kernel)) (Block.ok.part holds20_34 0 424 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_32 491 3515) (Block.part data20_33 0 530))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 491 3515 (by decide +kernel)) (Block.ok.part holds20_33 0 530 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_31 447 3559) (Block.part data20_32 0 491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 447 3559 (by decide +kernel)) (Block.ok.part holds20_32 0 491 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_30 383 3622) (Block.part data20_31 0 447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 383 3622 (by decide +kernel)) (Block.ok.part holds20_31 0 447 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_29 373 3633) (Block.part data20_30 0 383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 373 3633 (by decide +kernel)) (Block.ok.part holds20_30 0 383 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_28 166 3839) (Block.part data20_29 0 373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 166 3839 (by decide +kernel)) (Block.ok.part holds20_29 0 373 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_27 6 4000) (Block.part data20_28 0 166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 6 4000 (by decide +kernel)) (Block.ok.part holds20_28 0 166 (by decide +kernel)))
