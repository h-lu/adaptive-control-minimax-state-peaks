module

public import PeakReview.Proofs.Press8.Part00235

/-! Terminal root 8. The kernel checks every transition on 145,625 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds31_56 : Block.ok 8 data31_56 :=
  Block.pass (b := (Block.add (Block.part data32_67 989 3059) (Block.part data32_68 0 1738))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_67 989 3059 (by decide +kernel)) (Block.ok.part holds32_68 0 1738 (by decide +kernel)))

theorem holds31_55 : Block.ok 8 data31_55 :=
  Block.pass (b := (Block.add (Block.part data32_65 3968 81) (Block.add data32_66 (Block.part data32_67 0 989)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_65 3968 81 (by decide +kernel)) (Block.ok.add holds32_66 (Block.ok.part holds32_67 0 989 (by decide +kernel))))

theorem holds31_54 : Block.ok 8 data31_54 :=
  Block.pass (b := (Block.add (Block.part data32_64 3287 761) (Block.part data32_65 0 3968))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_64 3287 761 (by decide +kernel)) (Block.ok.part holds32_65 0 3968 (by decide +kernel)))

theorem holds31_53 : Block.ok 8 data31_53 :=
  Block.pass (b := (Block.add (Block.part data32_63 2611 1438) (Block.part data32_64 0 3287))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_63 2611 1438 (by decide +kernel)) (Block.ok.part holds32_64 0 3287 (by decide +kernel)))

theorem holds31_52 : Block.ok 8 data31_52 :=
  Block.pass (b := (Block.add (Block.part data32_62 1869 2179) (Block.part data32_63 0 2611))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_62 1869 2179 (by decide +kernel)) (Block.ok.part holds32_63 0 2611 (by decide +kernel)))

theorem holds31_51 : Block.ok 8 data31_51 :=
  Block.pass (b := (Block.add (Block.part data32_61 1110 2938) (Block.part data32_62 0 1869))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_61 1110 2938 (by decide +kernel)) (Block.ok.part holds32_62 0 1869 (by decide +kernel)))

theorem holds31_50 : Block.ok 8 data31_50 :=
  Block.pass (b := (Block.add (Block.part data32_60 193 3856) (Block.part data32_61 0 1110))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_60 193 3856 (by decide +kernel)) (Block.ok.part holds32_61 0 1110 (by decide +kernel)))

theorem holds31_49 : Block.ok 8 data31_49 :=
  Block.pass (b := (Block.add (Block.part data32_58 3197 852) (Block.add data32_59 (Block.part data32_60 0 193)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_58 3197 852 (by decide +kernel)) (Block.ok.add holds32_59 (Block.ok.part holds32_60 0 193 (by decide +kernel))))

theorem holds31_48 : Block.ok 8 data31_48 :=
  Block.pass (b := (Block.add (Block.part data32_57 2199 1849) (Block.part data32_58 0 3197))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_57 2199 1849 (by decide +kernel)) (Block.ok.part holds32_58 0 3197 (by decide +kernel)))

theorem holds31_47 : Block.ok 8 data31_47 :=
  Block.pass (b := (Block.add (Block.part data32_56 1262 2786) (Block.part data32_57 0 2199))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_56 1262 2786 (by decide +kernel)) (Block.ok.part holds32_57 0 2199 (by decide +kernel)))

theorem holds31_46 : Block.ok 8 data31_46 :=
  Block.pass (b := (Block.add (Block.part data32_55 243 3806) (Block.part data32_56 0 1262))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_55 243 3806 (by decide +kernel)) (Block.ok.part holds32_56 0 1262 (by decide +kernel)))

theorem holds31_45 : Block.ok 8 data31_45 :=
  Block.pass (b := (Block.add (Block.part data32_53 3176 873) (Block.add data32_54 (Block.part data32_55 0 243)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_53 3176 873 (by decide +kernel)) (Block.ok.add holds32_54 (Block.ok.part holds32_55 0 243 (by decide +kernel))))

theorem holds31_44 : Block.ok 8 data31_44 :=
  Block.pass (b := (Block.add (Block.part data32_52 2140 1908) (Block.part data32_53 0 3176))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_52 2140 1908 (by decide +kernel)) (Block.ok.part holds32_53 0 3176 (by decide +kernel)))

theorem holds31_43 : Block.ok 8 data31_43 :=
  Block.pass (b := (Block.add (Block.part data32_51 1163 2886) (Block.part data32_52 0 2140))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_51 1163 2886 (by decide +kernel)) (Block.ok.part holds32_52 0 2140 (by decide +kernel)))

theorem holds31_42 : Block.ok 8 data31_42 :=
  Block.pass (b := (Block.add (Block.part data32_50 98 3950) (Block.part data32_51 0 1163))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_50 98 3950 (by decide +kernel)) (Block.ok.part holds32_51 0 1163 (by decide +kernel)))

theorem holds31_41 : Block.ok 8 data31_41 :=
  Block.pass (b := (Block.add (Block.part data32_48 3082 967) (Block.add data32_49 (Block.part data32_50 0 98)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_48 3082 967 (by decide +kernel)) (Block.ok.add holds32_49 (Block.ok.part holds32_50 0 98 (by decide +kernel))))

theorem holds31_40 : Block.ok 8 data31_40 :=
  Block.pass (b := (Block.add (Block.part data32_47 2307 1741) (Block.part data32_48 0 3082))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_47 2307 1741 (by decide +kernel)) (Block.ok.part holds32_48 0 3082 (by decide +kernel)))

theorem holds31_39 : Block.ok 8 data31_39 :=
  Block.pass (b := (Block.add (Block.part data32_46 1378 2671) (Block.part data32_47 0 2307))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_46 1378 2671 (by decide +kernel)) (Block.ok.part holds32_47 0 2307 (by decide +kernel)))

theorem holds31_38 : Block.ok 8 data31_38 :=
  Block.pass (b := (Block.add (Block.part data32_45 565 3483) (Block.part data32_46 0 1378))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_45 565 3483 (by decide +kernel)) (Block.ok.part holds32_46 0 1378 (by decide +kernel)))

theorem holds31_37 : Block.ok 8 data31_37 :=
  Block.pass (b := (Block.add (Block.part data32_43 3762 287) (Block.add data32_44 (Block.part data32_45 0 565)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_43 3762 287 (by decide +kernel)) (Block.ok.add holds32_44 (Block.ok.part holds32_45 0 565 (by decide +kernel))))

theorem holds31_36 : Block.ok 8 data31_36 :=
  Block.pass (b := (Block.add (Block.part data32_42 2998 1050) (Block.part data32_43 0 3762))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_42 2998 1050 (by decide +kernel)) (Block.ok.part holds32_43 0 3762 (by decide +kernel)))

theorem holds31_35 : Block.ok 8 data31_35 :=
  Block.pass (b := (Block.add (Block.part data32_41 2222 1827) (Block.part data32_42 0 2998))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_41 2222 1827 (by decide +kernel)) (Block.ok.part holds32_42 0 2998 (by decide +kernel)))

theorem holds31_34 : Block.ok 8 data31_34 :=
  Block.pass (b := (Block.add (Block.part data32_40 1564 2484) (Block.part data32_41 0 2222))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_40 1564 2484 (by decide +kernel)) (Block.ok.part holds32_41 0 2222 (by decide +kernel)))

theorem holds31_33 : Block.ok 8 data31_33 :=
  Block.pass (b := (Block.add (Block.part data32_39 751 3297) (Block.part data32_40 0 1564))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_39 751 3297 (by decide +kernel)) (Block.ok.part holds32_40 0 1564 (by decide +kernel)))

theorem holds31_32 : Block.ok 8 data31_32 :=
  Block.pass (b := (Block.add (Block.part data32_38 80 3969) (Block.part data32_39 0 751))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_38 80 3969 (by decide +kernel)) (Block.ok.part holds32_39 0 751 (by decide +kernel)))

theorem holds31_31 : Block.ok 8 data31_31 :=
  Block.pass (b := (Block.add (Block.part data32_36 3333 716) (Block.add data32_37 (Block.part data32_38 0 80)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_36 3333 716 (by decide +kernel)) (Block.ok.add holds32_37 (Block.ok.part holds32_38 0 80 (by decide +kernel))))

theorem holds31_30 : Block.ok 8 data31_30 :=
  Block.pass (b := (Block.add (Block.part data32_35 2662 1386) (Block.part data32_36 0 3333))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_35 2662 1386 (by decide +kernel)) (Block.ok.part holds32_36 0 3333 (by decide +kernel)))

theorem holds31_29 : Block.ok 8 data31_29 :=
  Block.pass (b := (Block.add (Block.part data32_34 2050 1999) (Block.part data32_35 0 2662))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_34 2050 1999 (by decide +kernel)) (Block.ok.part holds32_35 0 2662 (by decide +kernel)))

theorem holds31_28 : Block.ok 8 data31_28 :=
  Block.pass (b := (Block.add (Block.part data32_33 1383 2665) (Block.part data32_34 0 2050))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_33 1383 2665 (by decide +kernel)) (Block.ok.part holds32_34 0 2050 (by decide +kernel)))

theorem holds31_27 : Block.ok 8 data31_27 :=
  Block.pass (b := (Block.add (Block.part data32_32 706 3342) (Block.part data32_33 0 1383))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_32 706 3342 (by decide +kernel)) (Block.ok.part holds32_33 0 1383 (by decide +kernel)))

theorem holds31_26 : Block.ok 8 data31_26 :=
  Block.pass (b := (Block.add (Block.part data32_31 160 3889) (Block.part data32_32 0 706))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_31 160 3889 (by decide +kernel)) (Block.ok.part holds32_32 0 706 (by decide +kernel)))

theorem holds31_25 : Block.ok 8 data31_25 :=
  Block.pass (b := (Block.add (Block.part data32_29 3493 556) (Block.add data32_30 (Block.part data32_31 0 160)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_29 3493 556 (by decide +kernel)) (Block.ok.add holds32_30 (Block.ok.part holds32_31 0 160 (by decide +kernel))))

theorem holds31_24 : Block.ok 8 data31_24 :=
  Block.pass (b := (Block.add (Block.part data32_28 2674 1374) (Block.part data32_29 0 3493))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_28 2674 1374 (by decide +kernel)) (Block.ok.part holds32_29 0 3493 (by decide +kernel)))

theorem holds31_23 : Block.ok 8 data31_23 :=
  Block.pass (b := (Block.add (Block.part data32_27 1755 2293) (Block.part data32_28 0 2674))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_27 1755 2293 (by decide +kernel)) (Block.ok.part holds32_28 0 2674 (by decide +kernel)))

theorem holds31_22 : Block.ok 8 data31_22 :=
  Block.pass (b := (Block.add (Block.part data32_26 811 3238) (Block.part data32_27 0 1755))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_26 811 3238 (by decide +kernel)) (Block.ok.part holds32_27 0 1755 (by decide +kernel)))

theorem holds31_21 : Block.ok 8 data31_21 :=
  Block.pass (b := (Block.add (Block.part data32_24 3917 132) (Block.add data32_25 (Block.part data32_26 0 811)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_24 3917 132 (by decide +kernel)) (Block.ok.add holds32_25 (Block.ok.part holds32_26 0 811 (by decide +kernel))))
