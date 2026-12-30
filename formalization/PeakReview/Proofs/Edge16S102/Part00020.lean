module

public import PeakReview.Proofs.Edge16S102.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,658 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_55 : Block.ok 16 data24_55 :=
  Block.pass (b := (Block.add (Block.part data25_67 3509 511) (Block.add data25_68 (Block.part data25_69 0 1258)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_67 3509 511 (by decide +kernel)) (Block.ok.add holds25_68 (Block.ok.part holds25_69 0 1258 (by decide +kernel))))

theorem holds24_54 : Block.ok 16 data24_54 :=
  Block.pass (b := (Block.add (Block.part data25_66 1796 2224) (Block.part data25_67 0 3509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_66 1796 2224 (by decide +kernel)) (Block.ok.part holds25_67 0 3509 (by decide +kernel)))

theorem holds24_53 : Block.ok 16 data24_53 :=
  Block.pass (b := (Block.add (Block.part data25_64 3990 31) (Block.add data25_65 (Block.part data25_66 0 1796)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_64 3990 31 (by decide +kernel)) (Block.ok.add holds25_65 (Block.ok.part holds25_66 0 1796 (by decide +kernel))))

theorem holds24_52 : Block.ok 16 data24_52 :=
  Block.pass (b := (Block.add (Block.part data25_63 2204 1816) (Block.part data25_64 0 3990))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_63 2204 1816 (by decide +kernel)) (Block.ok.part holds25_64 0 3990 (by decide +kernel)))

theorem holds24_51 : Block.ok 16 data24_51 :=
  Block.pass (b := (Block.add (Block.part data25_62 430 3590) (Block.part data25_63 0 2204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_62 430 3590 (by decide +kernel)) (Block.ok.part holds25_63 0 2204 (by decide +kernel)))

theorem holds24_50 : Block.ok 16 data24_50 :=
  Block.pass (b := (Block.add (Block.part data25_60 2605 1416) (Block.add data25_61 (Block.part data25_62 0 430)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_60 2605 1416 (by decide +kernel)) (Block.ok.add holds25_61 (Block.ok.part holds25_62 0 430 (by decide +kernel))))

theorem holds24_49 : Block.ok 16 data24_49 :=
  Block.pass (b := (Block.add (Block.part data25_59 743 3277) (Block.part data25_60 0 2605))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_59 743 3277 (by decide +kernel)) (Block.ok.part holds25_60 0 2605 (by decide +kernel)))

theorem holds24_48 : Block.ok 16 data24_48 :=
  Block.pass (b := (Block.add (Block.part data25_57 3085 935) (Block.add data25_58 (Block.part data25_59 0 743)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_57 3085 935 (by decide +kernel)) (Block.ok.add holds25_58 (Block.ok.part holds25_59 0 743 (by decide +kernel))))

theorem holds24_47 : Block.ok 16 data24_47 :=
  Block.pass (b := (Block.add (Block.part data25_56 1405 2616) (Block.part data25_57 0 3085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_56 1405 2616 (by decide +kernel)) (Block.ok.part holds25_57 0 3085 (by decide +kernel)))

theorem holds24_46 : Block.ok 16 data24_46 :=
  Block.pass (b := (Block.add (Block.part data25_54 3835 185) (Block.add data25_55 (Block.part data25_56 0 1405)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_54 3835 185 (by decide +kernel)) (Block.ok.add holds25_55 (Block.ok.part holds25_56 0 1405 (by decide +kernel))))

theorem holds24_45 : Block.ok 16 data24_45 :=
  Block.pass (b := (Block.add (Block.part data25_53 2093 1927) (Block.part data25_54 0 3835))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_53 2093 1927 (by decide +kernel)) (Block.ok.part holds25_54 0 3835 (by decide +kernel)))

theorem holds24_44 : Block.ok 16 data24_44 :=
  Block.pass (b := (Block.add (Block.part data25_52 496 3524) (Block.part data25_53 0 2093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_52 496 3524 (by decide +kernel)) (Block.ok.part holds25_53 0 2093 (by decide +kernel)))

theorem holds24_43 : Block.ok 16 data24_43 :=
  Block.pass (b := (Block.add (Block.part data25_50 2953 1067) (Block.add data25_51 (Block.part data25_52 0 496)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_50 2953 1067 (by decide +kernel)) (Block.ok.add holds25_51 (Block.ok.part holds25_52 0 496 (by decide +kernel))))

theorem holds24_42 : Block.ok 16 data24_42 :=
  Block.pass (b := (Block.add (Block.part data25_49 1711 2309) (Block.part data25_50 0 2953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_49 1711 2309 (by decide +kernel)) (Block.ok.part holds25_50 0 2953 (by decide +kernel)))

theorem holds24_41 : Block.ok 16 data24_41 :=
  Block.pass (b := (Block.add (Block.part data25_48 359 3661) (Block.part data25_49 0 1711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_48 359 3661 (by decide +kernel)) (Block.ok.part holds25_49 0 1711 (by decide +kernel)))

theorem holds24_40 : Block.ok 16 data24_40 :=
  Block.pass (b := (Block.add (Block.part data25_46 2989 1031) (Block.add data25_47 (Block.part data25_48 0 359)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_46 2989 1031 (by decide +kernel)) (Block.ok.add holds25_47 (Block.ok.part holds25_48 0 359 (by decide +kernel))))

theorem holds24_39 : Block.ok 16 data24_39 :=
  Block.pass (b := (Block.add (Block.part data25_45 1604 2416) (Block.part data25_46 0 2989))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_45 1604 2416 (by decide +kernel)) (Block.ok.part holds25_46 0 2989 (by decide +kernel)))

theorem holds24_38 : Block.ok 16 data24_38 :=
  Block.pass (b := (Block.add (Block.part data25_44 182 3838) (Block.part data25_45 0 1604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_44 182 3838 (by decide +kernel)) (Block.ok.part holds25_45 0 1604 (by decide +kernel)))

theorem holds24_37 : Block.ok 16 data24_37 :=
  Block.pass (b := (Block.add (Block.part data25_42 2903 1117) (Block.add data25_43 (Block.part data25_44 0 182)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_42 2903 1117 (by decide +kernel)) (Block.ok.add holds25_43 (Block.ok.part holds25_44 0 182 (by decide +kernel))))

theorem holds24_36 : Block.ok 16 data24_36 :=
  Block.pass (b := (Block.add (Block.part data25_41 1552 2468) (Block.part data25_42 0 2903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_41 1552 2468 (by decide +kernel)) (Block.ok.part holds25_42 0 2903 (by decide +kernel)))

theorem holds24_35 : Block.ok 16 data24_35 :=
  Block.pass (b := (Block.add (Block.part data25_40 178 3842) (Block.part data25_41 0 1552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_40 178 3842 (by decide +kernel)) (Block.ok.part holds25_41 0 1552 (by decide +kernel)))

theorem holds24_34 : Block.ok 16 data24_34 :=
  Block.pass (b := (Block.add (Block.part data25_38 2734 1287) (Block.add data25_39 (Block.part data25_40 0 178)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_38 2734 1287 (by decide +kernel)) (Block.ok.add holds25_39 (Block.ok.part holds25_40 0 178 (by decide +kernel))))

theorem holds24_33 : Block.ok 16 data24_33 :=
  Block.pass (b := (Block.add (Block.part data25_37 1290 2730) (Block.part data25_38 0 2734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_37 1290 2730 (by decide +kernel)) (Block.ok.part holds25_38 0 2734 (by decide +kernel)))

theorem holds24_32 : Block.ok 16 data24_32 :=
  Block.pass (b := (Block.add (Block.part data25_35 3849 171) (Block.add data25_36 (Block.part data25_37 0 1290)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_35 3849 171 (by decide +kernel)) (Block.ok.add holds25_36 (Block.ok.part holds25_37 0 1290 (by decide +kernel))))

theorem holds24_31 : Block.ok 16 data24_31 :=
  Block.pass (b := (Block.add (Block.part data25_34 2452 1569) (Block.part data25_35 0 3849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_34 2452 1569 (by decide +kernel)) (Block.ok.part holds25_35 0 3849 (by decide +kernel)))

theorem holds24_30 : Block.ok 16 data24_30 :=
  Block.pass (b := (Block.add (Block.part data25_33 987 3033) (Block.part data25_34 0 2452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_33 987 3033 (by decide +kernel)) (Block.ok.part holds25_34 0 2452 (by decide +kernel)))

theorem holds24_29 : Block.ok 16 data24_29 :=
  Block.pass (b := (Block.add (Block.part data25_31 3688 332) (Block.add data25_32 (Block.part data25_33 0 987)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_31 3688 332 (by decide +kernel)) (Block.ok.add holds25_32 (Block.ok.part holds25_33 0 987 (by decide +kernel))))

theorem holds24_28 : Block.ok 16 data24_28 :=
  Block.pass (b := (Block.add (Block.part data25_30 2491 1530) (Block.part data25_31 0 3688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_30 2491 1530 (by decide +kernel)) (Block.ok.part holds25_31 0 3688 (by decide +kernel)))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part data25_29 1267 2753) (Block.part data25_30 0 2491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_29 1267 2753 (by decide +kernel)) (Block.ok.part holds25_30 0 2491 (by decide +kernel)))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part data25_27 3980 40) (Block.add data25_28 (Block.part data25_29 0 1267)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_27 3980 40 (by decide +kernel)) (Block.ok.add holds25_28 (Block.ok.part holds25_29 0 1267 (by decide +kernel))))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part data25_26 2754 1266) (Block.part data25_27 0 3980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_26 2754 1266 (by decide +kernel)) (Block.ok.part holds25_27 0 3980 (by decide +kernel)))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part data25_25 1500 2521) (Block.part data25_26 0 2754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_25 1500 2521 (by decide +kernel)) (Block.ok.part holds25_26 0 2754 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_24 438 3582) (Block.part data25_25 0 1500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_24 438 3582 (by decide +kernel)) (Block.ok.part holds25_25 0 1500 (by decide +kernel)))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_22 3299 721) (Block.add data25_23 (Block.part data25_24 0 438)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_22 3299 721 (by decide +kernel)) (Block.ok.add holds25_23 (Block.ok.part holds25_24 0 438 (by decide +kernel))))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_21 2584 1437) (Block.part data25_22 0 3299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_21 2584 1437 (by decide +kernel)) (Block.ok.part holds25_22 0 3299 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_20 1882 2138) (Block.part data25_21 0 2584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_20 1882 2138 (by decide +kernel)) (Block.ok.part holds25_21 0 2584 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_19 1501 2519) (Block.part data25_20 0 1882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 1501 2519 (by decide +kernel)) (Block.ok.part holds25_20 0 1882 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part data25_18 1362 2658) (Block.part data25_19 0 1501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_18 1362 2658 (by decide +kernel)) (Block.ok.part holds25_19 0 1501 (by decide +kernel)))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_17 1194 2827) (Block.part data25_18 0 1362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_17 1194 2827 (by decide +kernel)) (Block.ok.part holds25_18 0 1362 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_16 1106 2914) (Block.part data25_17 0 1194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 1106 2914 (by decide +kernel)) (Block.ok.part holds25_17 0 1194 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_15 1281 2739) (Block.part data25_16 0 1106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 1281 2739 (by decide +kernel)) (Block.ok.part holds25_16 0 1106 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_14 1542 2478) (Block.part data25_15 0 1281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 1542 2478 (by decide +kernel)) (Block.ok.part holds25_15 0 1281 (by decide +kernel)))
