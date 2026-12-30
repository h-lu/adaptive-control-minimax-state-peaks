module

public import PeakReview.Proofs.Edge20S015.Part00019

/-! Terminal root 20. The kernel checks every transition on 166,411 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S015
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_50 : Block.ok 20 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_39 3465 565) (Block.part data19_40 0 1779))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 3465 565 (by decide +kernel)) (Block.ok.part holds19_40 0 1779 (by decide +kernel)))

theorem holds18_49 : Block.ok 20 data18_49 :=
  Block.pass (b := (Block.part data19_39 1106 2359)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_39 1106 2359 (by decide +kernel))

theorem holds18_48 : Block.ok 20 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_38 2598 1433) (Block.part data19_39 0 1106))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 2598 1433 (by decide +kernel)) (Block.ok.part holds19_39 0 1106 (by decide +kernel)))

theorem holds18_47 : Block.ok 20 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_37 4020 10) (Block.part data19_38 0 2598))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 4020 10 (by decide +kernel)) (Block.ok.part holds19_38 0 2598 (by decide +kernel)))

theorem holds18_46 : Block.ok 20 data18_46 :=
  Block.pass (b := (Block.part data19_37 1099 2921)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_37 1099 2921 (by decide +kernel))

theorem holds18_45 : Block.ok 20 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_36 1877 2154) (Block.part data19_37 0 1099))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 1877 2154 (by decide +kernel)) (Block.ok.part holds19_37 0 1099 (by decide +kernel)))

theorem holds18_44 : Block.ok 20 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_35 2411 1619) (Block.part data19_36 0 1877))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 2411 1619 (by decide +kernel)) (Block.ok.part holds19_36 0 1877 (by decide +kernel)))

theorem holds18_43 : Block.ok 20 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_34 2963 1068) (Block.part data19_35 0 2411))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 2963 1068 (by decide +kernel)) (Block.ok.part holds19_35 0 2411 (by decide +kernel)))

theorem holds18_42 : Block.ok 20 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_33 3547 483) (Block.part data19_34 0 2963))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 3547 483 (by decide +kernel)) (Block.ok.part holds19_34 0 2963 (by decide +kernel)))

theorem holds18_41 : Block.ok 20 data18_41 :=
  Block.pass (b := (Block.part data19_33 106 3441)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_33 106 3441 (by decide +kernel))

theorem holds18_40 : Block.ok 20 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_32 665 3366) (Block.part data19_33 0 106))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 665 3366 (by decide +kernel)) (Block.ok.part holds19_33 0 106 (by decide +kernel)))

theorem holds18_39 : Block.ok 20 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_31 1221 2809) (Block.part data19_32 0 665))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 1221 2809 (by decide +kernel)) (Block.ok.part holds19_32 0 665 (by decide +kernel)))

theorem holds18_38 : Block.ok 20 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_30 1930 2101) (Block.part data19_31 0 1221))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 1930 2101 (by decide +kernel)) (Block.ok.part holds19_31 0 1221 (by decide +kernel)))

theorem holds18_37 : Block.ok 20 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_29 2749 1281) (Block.part data19_30 0 1930))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 2749 1281 (by decide +kernel)) (Block.ok.part holds19_30 0 1930 (by decide +kernel)))

theorem holds18_36 : Block.ok 20 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_28 3464 567) (Block.part data19_29 0 2749))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 3464 567 (by decide +kernel)) (Block.ok.part holds19_29 0 2749 (by decide +kernel)))

theorem holds18_35 : Block.ok 20 data18_35 :=
  Block.pass (b := (Block.part data19_28 160 3304)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_28 160 3304 (by decide +kernel))

theorem holds18_34 : Block.ok 20 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_27 818 3212) (Block.part data19_28 0 160))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 818 3212 (by decide +kernel)) (Block.ok.part holds19_28 0 160 (by decide +kernel)))

theorem holds18_33 : Block.ok 20 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_26 1613 2418) (Block.part data19_27 0 818))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 1613 2418 (by decide +kernel)) (Block.ok.part holds19_27 0 818 (by decide +kernel)))

theorem holds18_32 : Block.ok 20 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_25 2414 1616) (Block.part data19_26 0 1613))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 2414 1616 (by decide +kernel)) (Block.ok.part holds19_26 0 1613 (by decide +kernel)))

theorem holds18_31 : Block.ok 20 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_24 3212 819) (Block.part data19_25 0 2414))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 3212 819 (by decide +kernel)) (Block.ok.part holds19_25 0 2414 (by decide +kernel)))

theorem holds18_30 : Block.ok 20 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_23 4004 26) (Block.part data19_24 0 3212))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 4004 26 (by decide +kernel)) (Block.ok.part holds19_24 0 3212 (by decide +kernel)))

theorem holds18_29 : Block.ok 20 data18_29 :=
  Block.pass (b := (Block.part data19_23 861 3143)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_23 861 3143 (by decide +kernel))

theorem holds18_28 : Block.ok 20 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_22 1693 2338) (Block.part data19_23 0 861))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 1693 2338 (by decide +kernel)) (Block.ok.part holds19_23 0 861 (by decide +kernel)))

theorem holds18_27 : Block.ok 20 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_21 2596 1434) (Block.part data19_22 0 1693))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 2596 1434 (by decide +kernel)) (Block.ok.part holds19_22 0 1693 (by decide +kernel)))

theorem holds18_26 : Block.ok 20 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_20 3569 462) (Block.part data19_21 0 2596))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 3569 462 (by decide +kernel)) (Block.ok.part holds19_21 0 2596 (by decide +kernel)))

theorem holds18_25 : Block.ok 20 data18_25 :=
  Block.pass (b := (Block.part data19_20 553 3016)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_20 553 3016 (by decide +kernel))

theorem holds18_24 : Block.ok 20 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_19 1574 2456) (Block.part data19_20 0 553))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1574 2456 (by decide +kernel)) (Block.ok.part holds19_20 0 553 (by decide +kernel)))

theorem holds18_23 : Block.ok 20 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_18 2533 1498) (Block.part data19_19 0 1574))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 2533 1498 (by decide +kernel)) (Block.ok.part holds19_19 0 1574 (by decide +kernel)))

theorem holds18_22 : Block.ok 20 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_17 3560 470) (Block.part data19_18 0 2533))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 3560 470 (by decide +kernel)) (Block.ok.part holds19_18 0 2533 (by decide +kernel)))

theorem holds18_21 : Block.ok 20 data18_21 :=
  Block.pass (b := (Block.part data19_17 480 3080)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_17 480 3080 (by decide +kernel))

theorem holds18_20 : Block.ok 20 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_16 1198 2833) (Block.part data19_17 0 480))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 1198 2833 (by decide +kernel)) (Block.ok.part holds19_17 0 480 (by decide +kernel)))

theorem holds18_19 : Block.ok 20 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_15 1866 2164) (Block.part data19_16 0 1198))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 1866 2164 (by decide +kernel)) (Block.ok.part holds19_16 0 1198 (by decide +kernel)))

theorem holds18_18 : Block.ok 20 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_14 2459 1572) (Block.part data19_15 0 1866))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2459 1572 (by decide +kernel)) (Block.ok.part holds19_15 0 1866 (by decide +kernel)))

theorem holds18_17 : Block.ok 20 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_13 2948 1082) (Block.part data19_14 0 2459))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 2948 1082 (by decide +kernel)) (Block.ok.part holds19_14 0 2459 (by decide +kernel)))

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_12 3598 433) (Block.part data19_13 0 2948))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 3598 433 (by decide +kernel)) (Block.ok.part holds19_13 0 2948 (by decide +kernel)))

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.part data19_12 169 3429)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_12 169 3429 (by decide +kernel))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_11 730 3300) (Block.part data19_12 0 169))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 730 3300 (by decide +kernel)) (Block.ok.part holds19_12 0 169 (by decide +kernel)))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_10 1420 2611) (Block.part data19_11 0 730))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 1420 2611 (by decide +kernel)) (Block.ok.part holds19_11 0 730 (by decide +kernel)))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_9 2217 1813) (Block.part data19_10 0 1420))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 2217 1813 (by decide +kernel)) (Block.ok.part holds19_10 0 1420 (by decide +kernel)))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_8 3135 896) (Block.part data19_9 0 2217))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3135 896 (by decide +kernel)) (Block.ok.part holds19_9 0 2217 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_7 3956 74) (Block.part data19_8 0 3135))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3956 74 (by decide +kernel)) (Block.ok.part holds19_8 0 3135 (by decide +kernel)))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.part data19_7 410 3546)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_7 410 3546 (by decide +kernel))
