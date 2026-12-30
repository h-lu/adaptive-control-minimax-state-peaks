module

public import PeakReview.Proofs.Edge16S081.Part00062

/-! Terminal root 16. The kernel checks every transition on 167,502 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_28 2279 1747) (Block.part data20_29 0 2682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 2279 1747 (by decide +kernel)) (Block.ok.part holds20_29 0 2682 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_27 1858 2169) (Block.part data20_28 0 2279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 1858 2169 (by decide +kernel)) (Block.ok.part holds20_28 0 2279 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_26 1409 2617) (Block.part data20_27 0 1858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 1409 2617 (by decide +kernel)) (Block.ok.part holds20_27 0 1858 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_25 922 3105) (Block.part data20_26 0 1409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 922 3105 (by decide +kernel)) (Block.ok.part holds20_26 0 1409 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_24 595 3432) (Block.part data20_25 0 922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 595 3432 (by decide +kernel)) (Block.ok.part holds20_25 0 922 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_23 162 3864) (Block.part data20_24 0 595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 162 3864 (by decide +kernel)) (Block.ok.part holds20_24 0 595 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_21 3681 346) (Block.add data20_22 (Block.part data20_23 0 162)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 3681 346 (by decide +kernel)) (Block.ok.add holds20_22 (Block.ok.part holds20_23 0 162 (by decide +kernel))))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_20 3209 817) (Block.part data20_21 0 3681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 3209 817 (by decide +kernel)) (Block.ok.part holds20_21 0 3681 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_19 2742 1285) (Block.part data20_20 0 3209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 2742 1285 (by decide +kernel)) (Block.ok.part holds20_20 0 3209 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_18 2280 1746) (Block.part data20_19 0 2742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 2280 1746 (by decide +kernel)) (Block.ok.part holds20_19 0 2742 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_17 1812 2215) (Block.part data20_18 0 2280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 1812 2215 (by decide +kernel)) (Block.ok.part holds20_18 0 2280 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_16 1371 2656) (Block.part data20_17 0 1812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 1371 2656 (by decide +kernel)) (Block.ok.part holds20_17 0 1812 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_15 1044 2982) (Block.part data20_16 0 1371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 1044 2982 (by decide +kernel)) (Block.ok.part holds20_16 0 1371 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_14 631 3396) (Block.part data20_15 0 1044))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 631 3396 (by decide +kernel)) (Block.ok.part holds20_15 0 1044 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_13 351 3675) (Block.part data20_14 0 631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 351 3675 (by decide +kernel)) (Block.ok.part holds20_14 0 631 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_12 49 3978) (Block.part data20_13 0 351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 49 3978 (by decide +kernel)) (Block.ok.part holds20_13 0 351 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_10 3799 227) (Block.add data20_11 (Block.part data20_12 0 49)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3799 227 (by decide +kernel)) (Block.ok.add holds20_11 (Block.ok.part holds20_12 0 49 (by decide +kernel))))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_9 3454 573) (Block.part data20_10 0 3799))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3454 573 (by decide +kernel)) (Block.ok.part holds20_10 0 3799 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_8 2865 1162) (Block.part data20_9 0 3454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2865 1162 (by decide +kernel)) (Block.ok.part holds20_9 0 3454 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_7 2199 1827) (Block.part data20_8 0 2865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2199 1827 (by decide +kernel)) (Block.ok.part holds20_8 0 2865 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_6 1637 2390) (Block.part data20_7 0 2199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1637 2390 (by decide +kernel)) (Block.ok.part holds20_7 0 2199 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 1178 2848) (Block.part data20_6 0 1637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1178 2848 (by decide +kernel)) (Block.ok.part holds20_6 0 1637 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 777 3250) (Block.part data20_5 0 1178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 777 3250 (by decide +kernel)) (Block.ok.part holds20_5 0 1178 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 544 3483) (Block.part data20_4 0 777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 544 3483 (by decide +kernel)) (Block.ok.part holds20_4 0 777 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 233 3793) (Block.part data20_3 0 544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 233 3793 (by decide +kernel)) (Block.ok.part holds20_3 0 544 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 85 3942) (Block.part data20_2 0 233))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 85 3942 (by decide +kernel)) (Block.ok.part holds20_2 0 233 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 85))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 85 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_48 2932 1055) data19_49)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 2932 1055 (by decide +kernel)) holds19_49)

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_47 1892 2095) (Block.part data19_48 0 2932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 1892 2095 (by decide +kernel)) (Block.ok.part holds19_48 0 2932 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_46 836 3151) (Block.part data19_47 0 1892))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 836 3151 (by decide +kernel)) (Block.ok.part holds19_47 0 1892 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_44 3825 162) (Block.add data19_45 (Block.part data19_46 0 836)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 3825 162 (by decide +kernel)) (Block.ok.add holds19_45 (Block.ok.part holds19_46 0 836 (by decide +kernel))))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_43 2661 1326) (Block.part data19_44 0 3825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 2661 1326 (by decide +kernel)) (Block.ok.part holds19_44 0 3825 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_42 1593 2394) (Block.part data19_43 0 2661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 1593 2394 (by decide +kernel)) (Block.ok.part holds19_43 0 2661 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_41 558 3428) (Block.part data19_42 0 1593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 558 3428 (by decide +kernel)) (Block.ok.part holds19_42 0 1593 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_39 3528 459) (Block.add data19_40 (Block.part data19_41 0 558)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 3528 459 (by decide +kernel)) (Block.ok.add holds19_40 (Block.ok.part holds19_41 0 558 (by decide +kernel))))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_38 2509 1478) (Block.part data19_39 0 3528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 2509 1478 (by decide +kernel)) (Block.ok.part holds19_39 0 3528 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_37 1594 2393) (Block.part data19_38 0 2509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 1594 2393 (by decide +kernel)) (Block.ok.part holds19_38 0 2509 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_36 519 3468) (Block.part data19_37 0 1594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 519 3468 (by decide +kernel)) (Block.ok.part holds19_37 0 1594 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_34 3261 726) (Block.add data19_35 (Block.part data19_36 0 519)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 3261 726 (by decide +kernel)) (Block.ok.add holds19_35 (Block.ok.part holds19_36 0 519 (by decide +kernel))))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_33 2358 1628) (Block.part data19_34 0 3261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 2358 1628 (by decide +kernel)) (Block.ok.part holds19_34 0 3261 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_32 1633 2354) (Block.part data19_33 0 2358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 1633 2354 (by decide +kernel)) (Block.ok.part holds19_33 0 2358 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_31 901 3086) (Block.part data19_32 0 1633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 901 3086 (by decide +kernel)) (Block.ok.part holds19_32 0 1633 (by decide +kernel)))
