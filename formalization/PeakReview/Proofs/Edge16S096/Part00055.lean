module

public import PeakReview.Proofs.Edge16S096.Part00048

/-! Terminal root 16. The kernel checks every transition on 167,842 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_49 : Block.ok 16 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_55 3518 496) (Block.part data19_56 0 3906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_55 3518 496 (by decide +kernel)) (Block.ok.part holds19_56 0 3906 (by decide +kernel)))

theorem holds18_48 : Block.ok 16 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_54 3159 855) (Block.part data19_55 0 3518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_54 3159 855 (by decide +kernel)) (Block.ok.part holds19_55 0 3518 (by decide +kernel)))

theorem holds18_47 : Block.ok 16 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_53 2800 1214) (Block.part data19_54 0 3159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_53 2800 1214 (by decide +kernel)) (Block.ok.part holds19_54 0 3159 (by decide +kernel)))

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_52 2394 1620) (Block.part data19_53 0 2800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 2394 1620 (by decide +kernel)) (Block.ok.part holds19_53 0 2800 (by decide +kernel)))

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_51 2078 1936) (Block.part data19_52 0 2394))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 2078 1936 (by decide +kernel)) (Block.ok.part holds19_52 0 2394 (by decide +kernel)))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_50 1576 2438) (Block.part data19_51 0 2078))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 1576 2438 (by decide +kernel)) (Block.ok.part holds19_51 0 2078 (by decide +kernel)))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_49 1083 2931) (Block.part data19_50 0 1576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 1083 2931 (by decide +kernel)) (Block.ok.part holds19_50 0 1576 (by decide +kernel)))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_48 615 3399) (Block.part data19_49 0 1083))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 615 3399 (by decide +kernel)) (Block.ok.part holds19_49 0 1083 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_47 211 3803) (Block.part data19_48 0 615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 211 3803 (by decide +kernel)) (Block.ok.part holds19_48 0 615 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_45 3649 365) (Block.add data19_46 (Block.part data19_47 0 211)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 3649 365 (by decide +kernel)) (Block.ok.add holds19_46 (Block.ok.part holds19_47 0 211 (by decide +kernel))))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_44 3144 870) (Block.part data19_45 0 3649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 3144 870 (by decide +kernel)) (Block.ok.part holds19_45 0 3649 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_43 2422 1592) (Block.part data19_44 0 3144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 2422 1592 (by decide +kernel)) (Block.ok.part holds19_44 0 3144 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_42 1693 2321) (Block.part data19_43 0 2422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 1693 2321 (by decide +kernel)) (Block.ok.part holds19_43 0 2422 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_41 1106 2908) (Block.part data19_42 0 1693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 1106 2908 (by decide +kernel)) (Block.ok.part holds19_42 0 1693 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_40 405 3609) (Block.part data19_41 0 1106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 405 3609 (by decide +kernel)) (Block.ok.part holds19_41 0 1106 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_38 3725 289) (Block.add data19_39 (Block.part data19_40 0 405)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 3725 289 (by decide +kernel)) (Block.ok.add holds19_39 (Block.ok.part holds19_40 0 405 (by decide +kernel))))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_37 2966 1048) (Block.part data19_38 0 3725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 2966 1048 (by decide +kernel)) (Block.ok.part holds19_38 0 3725 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_36 2066 1948) (Block.part data19_37 0 2966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 2066 1948 (by decide +kernel)) (Block.ok.part holds19_37 0 2966 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_35 1141 2873) (Block.part data19_36 0 2066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 1141 2873 (by decide +kernel)) (Block.ok.part holds19_36 0 2066 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_34 455 3558) (Block.part data19_35 0 1141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 455 3558 (by decide +kernel)) (Block.ok.part holds19_35 0 1141 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_32 3773 241) (Block.add data19_33 (Block.part data19_34 0 455)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 3773 241 (by decide +kernel)) (Block.ok.add holds19_33 (Block.ok.part holds19_34 0 455 (by decide +kernel))))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_31 3204 810) (Block.part data19_32 0 3773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 3204 810 (by decide +kernel)) (Block.ok.part holds19_32 0 3773 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_30 2601 1413) (Block.part data19_31 0 3204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 2601 1413 (by decide +kernel)) (Block.ok.part holds19_31 0 3204 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_29 1908 2106) (Block.part data19_30 0 2601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 1908 2106 (by decide +kernel)) (Block.ok.part holds19_30 0 2601 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_28 1519 2495) (Block.part data19_29 0 1908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 1519 2495 (by decide +kernel)) (Block.ok.part holds19_29 0 1908 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_27 942 3072) (Block.part data19_28 0 1519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 942 3072 (by decide +kernel)) (Block.ok.part holds19_28 0 1519 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_26 156 3858) (Block.part data19_27 0 942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 156 3858 (by decide +kernel)) (Block.ok.part holds19_27 0 942 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_24 3404 610) (Block.add data19_25 (Block.part data19_26 0 156)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 3404 610 (by decide +kernel)) (Block.ok.add holds19_25 (Block.ok.part holds19_26 0 156 (by decide +kernel))))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_23 2692 1321) (Block.part data19_24 0 3404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 2692 1321 (by decide +kernel)) (Block.ok.part holds19_24 0 3404 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_22 2027 1987) (Block.part data19_23 0 2692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 2027 1987 (by decide +kernel)) (Block.ok.part holds19_23 0 2692 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_21 1384 2630) (Block.part data19_22 0 2027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 1384 2630 (by decide +kernel)) (Block.ok.part holds19_22 0 2027 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_20 740 3274) (Block.part data19_21 0 1384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 740 3274 (by decide +kernel)) (Block.ok.part holds19_21 0 1384 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_19 17 3997) (Block.part data19_20 0 740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 17 3997 (by decide +kernel)) (Block.ok.part holds19_20 0 740 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_17 3367 647) (Block.add data19_18 (Block.part data19_19 0 17)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 3367 647 (by decide +kernel)) (Block.ok.add holds19_18 (Block.ok.part holds19_19 0 17 (by decide +kernel))))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_16 2630 1384) (Block.part data19_17 0 3367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 2630 1384 (by decide +kernel)) (Block.ok.part holds19_17 0 3367 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_15 2005 2009) (Block.part data19_16 0 2630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 2005 2009 (by decide +kernel)) (Block.ok.part holds19_16 0 2630 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_14 1343 2671) (Block.part data19_15 0 2005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 1343 2671 (by decide +kernel)) (Block.ok.part holds19_15 0 2005 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_13 790 3224) (Block.part data19_14 0 1343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 790 3224 (by decide +kernel)) (Block.ok.part holds19_14 0 1343 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_12 237 3777) (Block.part data19_13 0 790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 237 3777 (by decide +kernel)) (Block.ok.part holds19_13 0 790 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_10 3766 248) (Block.add data19_11 (Block.part data19_12 0 237)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 3766 248 (by decide +kernel)) (Block.ok.add holds19_11 (Block.ok.part holds19_12 0 237 (by decide +kernel))))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_9 3249 765) (Block.part data19_10 0 3766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 3249 765 (by decide +kernel)) (Block.ok.part holds19_10 0 3766 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 2684 1330) (Block.part data19_9 0 3249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 2684 1330 (by decide +kernel)) (Block.ok.part holds19_9 0 3249 (by decide +kernel)))
