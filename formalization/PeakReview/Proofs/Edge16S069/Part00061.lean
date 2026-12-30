module

public import PeakReview.Proofs.Edge16S069.Part00054

/-! Terminal root 16. The kernel checks every transition on 167,482 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_44 : Block.ok 16 data17_44 :=
  Block.pass (b := (Block.add (Block.part data18_52 1838 2137) (Block.part data18_53 0 2838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_52 1838 2137 (by decide +kernel)) (Block.ok.part holds18_53 0 2838 (by decide +kernel)))

theorem holds17_43 : Block.ok 16 data17_43 :=
  Block.pass (b := (Block.add (Block.part data18_51 681 3294) (Block.part data18_52 0 1838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_51 681 3294 (by decide +kernel)) (Block.ok.part holds18_52 0 1838 (by decide +kernel)))

theorem holds17_42 : Block.ok 16 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_49 3574 401) (Block.add data18_50 (Block.part data18_51 0 681)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 3574 401 (by decide +kernel)) (Block.ok.add holds18_50 (Block.ok.part holds18_51 0 681 (by decide +kernel))))

theorem holds17_41 : Block.ok 16 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_48 2523 1452) (Block.part data18_49 0 3574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 2523 1452 (by decide +kernel)) (Block.ok.part holds18_49 0 3574 (by decide +kernel)))

theorem holds17_40 : Block.ok 16 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_47 1489 2486) (Block.part data18_48 0 2523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_47 1489 2486 (by decide +kernel)) (Block.ok.part holds18_48 0 2523 (by decide +kernel)))

theorem holds17_39 : Block.ok 16 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_46 501 3474) (Block.part data18_47 0 1489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_46 501 3474 (by decide +kernel)) (Block.ok.part holds18_47 0 1489 (by decide +kernel)))

theorem holds17_38 : Block.ok 16 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_44 3550 425) (Block.add data18_45 (Block.part data18_46 0 501)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 3550 425 (by decide +kernel)) (Block.ok.add holds18_45 (Block.ok.part holds18_46 0 501 (by decide +kernel))))

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_43 2694 1282) (Block.part data18_44 0 3550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 2694 1282 (by decide +kernel)) (Block.ok.part holds18_44 0 3550 (by decide +kernel)))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_42 1677 2298) (Block.part data18_43 0 2694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 1677 2298 (by decide +kernel)) (Block.ok.part holds18_43 0 2694 (by decide +kernel)))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_41 775 3200) (Block.part data18_42 0 1677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 775 3200 (by decide +kernel)) (Block.ok.part holds18_42 0 1677 (by decide +kernel)))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_40 33 3942) (Block.part data18_41 0 775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 33 3942 (by decide +kernel)) (Block.ok.part holds18_41 0 775 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_38 3135 840) (Block.add data18_39 (Block.part data18_40 0 33)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 3135 840 (by decide +kernel)) (Block.ok.add holds18_39 (Block.ok.part holds18_40 0 33 (by decide +kernel))))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_37 2141 1834) (Block.part data18_38 0 3135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 2141 1834 (by decide +kernel)) (Block.ok.part holds18_38 0 3135 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_36 1154 2821) (Block.part data18_37 0 2141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 1154 2821 (by decide +kernel)) (Block.ok.part holds18_37 0 2141 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_35 237 3738) (Block.part data18_36 0 1154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 237 3738 (by decide +kernel)) (Block.ok.part holds18_36 0 1154 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_33 3322 653) (Block.add data18_34 (Block.part data18_35 0 237)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 3322 653 (by decide +kernel)) (Block.ok.add holds18_34 (Block.ok.part holds18_35 0 237 (by decide +kernel))))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_32 2390 1585) (Block.part data18_33 0 3322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 2390 1585 (by decide +kernel)) (Block.ok.part holds18_33 0 3322 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_31 1560 2415) (Block.part data18_32 0 2390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 1560 2415 (by decide +kernel)) (Block.ok.part holds18_32 0 2390 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_30 683 3292) (Block.part data18_31 0 1560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 683 3292 (by decide +kernel)) (Block.ok.part holds18_31 0 1560 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_28 3822 153) (Block.add data18_29 (Block.part data18_30 0 683)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 3822 153 (by decide +kernel)) (Block.ok.add holds18_29 (Block.ok.part holds18_30 0 683 (by decide +kernel))))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_27 2958 1017) (Block.part data18_28 0 3822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 2958 1017 (by decide +kernel)) (Block.ok.part holds18_28 0 3822 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_26 2170 1805) (Block.part data18_27 0 2958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 2170 1805 (by decide +kernel)) (Block.ok.part holds18_27 0 2958 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_25 1348 2627) (Block.part data18_26 0 2170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 1348 2627 (by decide +kernel)) (Block.ok.part holds18_26 0 2170 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_24 509 3466) (Block.part data18_25 0 1348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 509 3466 (by decide +kernel)) (Block.ok.part holds18_25 0 1348 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_22 3735 240) (Block.add data18_23 (Block.part data18_24 0 509)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 3735 240 (by decide +kernel)) (Block.ok.add holds18_23 (Block.ok.part holds18_24 0 509 (by decide +kernel))))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_21 2966 1010) (Block.part data18_22 0 3735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 2966 1010 (by decide +kernel)) (Block.ok.part holds18_22 0 3735 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_20 2424 1551) (Block.part data18_21 0 2966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 2424 1551 (by decide +kernel)) (Block.ok.part holds18_21 0 2966 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_19 1738 2237) (Block.part data18_20 0 2424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 1738 2237 (by decide +kernel)) (Block.ok.part holds18_20 0 2424 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_18 1033 2942) (Block.part data18_19 0 1738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 1033 2942 (by decide +kernel)) (Block.ok.part holds18_19 0 1738 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_17 374 3601) (Block.part data18_18 0 1033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 374 3601 (by decide +kernel)) (Block.ok.part holds18_18 0 1033 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_15 3703 272) (Block.add data18_16 (Block.part data18_17 0 374)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 3703 272 (by decide +kernel)) (Block.ok.add holds18_16 (Block.ok.part holds18_17 0 374 (by decide +kernel))))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_14 2978 997) (Block.part data18_15 0 3703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 2978 997 (by decide +kernel)) (Block.ok.part holds18_15 0 3703 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_13 2323 1652) (Block.part data18_14 0 2978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 2323 1652 (by decide +kernel)) (Block.ok.part holds18_14 0 2978 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_12 1624 2351) (Block.part data18_13 0 2323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 1624 2351 (by decide +kernel)) (Block.ok.part holds18_13 0 2323 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_11 1017 2958) (Block.part data18_12 0 1624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 1017 2958 (by decide +kernel)) (Block.ok.part holds18_12 0 1624 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_10 591 3384) (Block.part data18_11 0 1017))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 591 3384 (by decide +kernel)) (Block.ok.part holds18_11 0 1017 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_8 3914 61) (Block.add data18_9 (Block.part data18_10 0 591)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 3914 61 (by decide +kernel)) (Block.ok.add holds18_9 (Block.ok.part holds18_10 0 591 (by decide +kernel))))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 3455 520) (Block.part data18_8 0 3914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 3455 520 (by decide +kernel)) (Block.ok.part holds18_8 0 3914 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 2981 994) (Block.part data18_7 0 3455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 2981 994 (by decide +kernel)) (Block.ok.part holds18_7 0 3455 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 2309 1666) (Block.part data18_6 0 2981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 2309 1666 (by decide +kernel)) (Block.ok.part holds18_6 0 2981 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 1787 2188) (Block.part data18_5 0 2309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 1787 2188 (by decide +kernel)) (Block.ok.part holds18_5 0 2309 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 1283 2692) (Block.part data18_4 0 1787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 1283 2692 (by decide +kernel)) (Block.ok.part holds18_4 0 1787 (by decide +kernel)))
