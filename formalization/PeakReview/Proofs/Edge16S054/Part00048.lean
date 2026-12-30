module

public import PeakReview.Proofs.Edge16S054.Part00041

/-! Terminal root 16. The kernel checks every transition on 167,720 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S054
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_24 847 3094) (Block.part data21_25 0 585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 847 3094 (by decide +kernel)) (Block.ok.part holds21_25 0 585 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_23 1094 2847) (Block.part data21_24 0 847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 1094 2847 (by decide +kernel)) (Block.ok.part holds21_24 0 847 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_22 1362 2579) (Block.part data21_23 0 1094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 1362 2579 (by decide +kernel)) (Block.ok.part holds21_23 0 1094 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_21 1834 2107) (Block.part data21_22 0 1362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 1834 2107 (by decide +kernel)) (Block.ok.part holds21_22 0 1362 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_20 2182 1759) (Block.part data21_21 0 1834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 2182 1759 (by decide +kernel)) (Block.ok.part holds21_21 0 1834 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_19 2508 1433) (Block.part data21_20 0 2182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 2508 1433 (by decide +kernel)) (Block.ok.part holds21_20 0 2182 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_18 2828 1113) (Block.part data21_19 0 2508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 2828 1113 (by decide +kernel)) (Block.ok.part holds21_19 0 2508 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_17 3150 791) (Block.part data21_18 0 2828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 3150 791 (by decide +kernel)) (Block.ok.part holds21_18 0 2828 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_16 3561 380) (Block.part data21_17 0 3150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 3561 380 (by decide +kernel)) (Block.ok.part holds21_17 0 3150 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_15 3854 87) (Block.part data21_16 0 3561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 3854 87 (by decide +kernel)) (Block.ok.part holds21_16 0 3561 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.part data21_15 190 3664)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_15 190 3664 (by decide +kernel))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_14 520 3420) (Block.part data21_15 0 190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 520 3420 (by decide +kernel)) (Block.ok.part holds21_15 0 190 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_13 983 2958) (Block.part data21_14 0 520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 983 2958 (by decide +kernel)) (Block.ok.part holds21_14 0 520 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_12 1480 2461) (Block.part data21_13 0 983))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 1480 2461 (by decide +kernel)) (Block.ok.part holds21_13 0 983 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_11 2046 1895) (Block.part data21_12 0 1480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2046 1895 (by decide +kernel)) (Block.ok.part holds21_12 0 1480 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_10 2431 1510) (Block.part data21_11 0 2046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2431 1510 (by decide +kernel)) (Block.ok.part holds21_11 0 2046 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_9 2889 1052) (Block.part data21_10 0 2431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2889 1052 (by decide +kernel)) (Block.ok.part holds21_10 0 2431 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_8 3539 402) (Block.part data21_9 0 2889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3539 402 (by decide +kernel)) (Block.ok.part holds21_9 0 2889 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.part data21_8 282 3257)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 282 3257 (by decide +kernel))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_7 1399 2542) (Block.part data21_8 0 282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1399 2542 (by decide +kernel)) (Block.ok.part holds21_8 0 282 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_6 2549 1392) (Block.part data21_7 0 1399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2549 1392 (by decide +kernel)) (Block.ok.part holds21_7 0 1399 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_5 3572 369) (Block.part data21_6 0 2549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3572 369 (by decide +kernel)) (Block.ok.part holds21_6 0 2549 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.part data21_5 779 2793)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 779 2793 (by decide +kernel))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 2070 1871) (Block.part data21_5 0 779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2070 1871 (by decide +kernel)) (Block.ok.part holds21_5 0 779 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 3117 824) (Block.part data21_4 0 2070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3117 824 (by decide +kernel)) (Block.ok.part holds21_4 0 2070 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.part data21_3 323 2794)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 323 2794 (by decide +kernel))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 1380 2561) (Block.part data21_3 0 323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1380 2561 (by decide +kernel)) (Block.ok.part holds21_3 0 323 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2365 1576) (Block.part data21_2 0 1380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2365 1576 (by decide +kernel)) (Block.ok.part holds21_2 0 1380 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3257 683) (Block.part data21_1 0 2365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3257 683 (by decide +kernel)) (Block.ok.part holds21_1 0 2365 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3257)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3257 (by decide +kernel))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_48 3634 345) data20_49)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 3634 345 (by decide +kernel)) holds20_49)

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_47 3389 590) (Block.part data20_48 0 3634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 3389 590 (by decide +kernel)) (Block.ok.part holds20_48 0 3634 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_46 3217 761) (Block.part data20_47 0 3389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 3217 761 (by decide +kernel)) (Block.ok.part holds20_47 0 3389 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_45 2952 1027) (Block.part data20_46 0 3217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 2952 1027 (by decide +kernel)) (Block.ok.part holds20_46 0 3217 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_44 2575 1404) (Block.part data20_45 0 2952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 2575 1404 (by decide +kernel)) (Block.ok.part holds20_45 0 2952 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_43 2235 1744) (Block.part data20_44 0 2575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 2235 1744 (by decide +kernel)) (Block.ok.part holds20_44 0 2575 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_42 1880 2098) (Block.part data20_43 0 2235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 1880 2098 (by decide +kernel)) (Block.ok.part holds20_43 0 2235 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_41 1499 2480) (Block.part data20_42 0 1880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 1499 2480 (by decide +kernel)) (Block.ok.part holds20_42 0 1880 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_40 1100 2879) (Block.part data20_41 0 1499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 1100 2879 (by decide +kernel)) (Block.ok.part holds20_41 0 1499 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_39 798 3180) (Block.part data20_40 0 1100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 798 3180 (by decide +kernel)) (Block.ok.part holds20_40 0 1100 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_38 491 3488) (Block.part data20_39 0 798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 491 3488 (by decide +kernel)) (Block.ok.part holds20_39 0 798 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_37 216 3763) (Block.part data20_38 0 491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 216 3763 (by decide +kernel)) (Block.ok.part holds20_38 0 491 (by decide +kernel)))
