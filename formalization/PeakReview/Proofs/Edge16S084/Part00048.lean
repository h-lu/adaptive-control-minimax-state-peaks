module

public import PeakReview.Proofs.Edge16S084.Part00041

/-! Terminal root 16. The kernel checks every transition on 168,456 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_70 : Block.ok 16 data19_70 :=
  Block.pass (b := (Block.add (Block.part data20_78 140 3873) (Block.part data20_79 0 744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_78 140 3873 (by decide +kernel)) (Block.ok.part holds20_79 0 744 (by decide +kernel)))

theorem holds19_69 : Block.ok 16 data19_69 :=
  Block.pass (b := (Block.add (Block.part data20_76 3479 534) (Block.add data20_77 (Block.part data20_78 0 140)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_76 3479 534 (by decide +kernel)) (Block.ok.add holds20_77 (Block.ok.part holds20_78 0 140 (by decide +kernel))))

theorem holds19_68 : Block.ok 16 data19_68 :=
  Block.pass (b := (Block.add (Block.part data20_75 2869 1144) (Block.part data20_76 0 3479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_75 2869 1144 (by decide +kernel)) (Block.ok.part holds20_76 0 3479 (by decide +kernel)))

theorem holds19_67 : Block.ok 16 data19_67 :=
  Block.pass (b := (Block.add (Block.part data20_74 2212 1801) (Block.part data20_75 0 2869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_74 2212 1801 (by decide +kernel)) (Block.ok.part holds20_75 0 2869 (by decide +kernel)))

theorem holds19_66 : Block.ok 16 data19_66 :=
  Block.pass (b := (Block.add (Block.part data20_73 1498 2515) (Block.part data20_74 0 2212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_73 1498 2515 (by decide +kernel)) (Block.ok.part holds20_74 0 2212 (by decide +kernel)))

theorem holds19_65 : Block.ok 16 data19_65 :=
  Block.pass (b := (Block.add (Block.part data20_72 614 3399) (Block.part data20_73 0 1498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_72 614 3399 (by decide +kernel)) (Block.ok.part holds20_73 0 1498 (by decide +kernel)))

theorem holds19_64 : Block.ok 16 data19_64 :=
  Block.pass (b := (Block.add (Block.part data20_70 3683 329) (Block.add data20_71 (Block.part data20_72 0 614)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_70 3683 329 (by decide +kernel)) (Block.ok.add holds20_71 (Block.ok.part holds20_72 0 614 (by decide +kernel))))

theorem holds19_63 : Block.ok 16 data19_63 :=
  Block.pass (b := (Block.add (Block.part data20_69 2656 1357) (Block.part data20_70 0 3683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_69 2656 1357 (by decide +kernel)) (Block.ok.part holds20_70 0 3683 (by decide +kernel)))

theorem holds19_62 : Block.ok 16 data19_62 :=
  Block.pass (b := (Block.add (Block.part data20_68 2092 1921) (Block.part data20_69 0 2656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_68 2092 1921 (by decide +kernel)) (Block.ok.part holds20_69 0 2656 (by decide +kernel)))

theorem holds19_61 : Block.ok 16 data19_61 :=
  Block.pass (b := (Block.add (Block.part data20_67 1480 2533) (Block.part data20_68 0 2092))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_67 1480 2533 (by decide +kernel)) (Block.ok.part holds20_68 0 2092 (by decide +kernel)))

theorem holds19_60 : Block.ok 16 data19_60 :=
  Block.pass (b := (Block.add (Block.part data20_66 716 3297) (Block.part data20_67 0 1480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_66 716 3297 (by decide +kernel)) (Block.ok.part holds20_67 0 1480 (by decide +kernel)))

theorem holds19_59 : Block.ok 16 data19_59 :=
  Block.pass (b := (Block.add (Block.part data20_64 3974 39) (Block.add data20_65 (Block.part data20_66 0 716)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_64 3974 39 (by decide +kernel)) (Block.ok.add holds20_65 (Block.ok.part holds20_66 0 716 (by decide +kernel))))

theorem holds19_58 : Block.ok 16 data19_58 :=
  Block.pass (b := (Block.add (Block.part data20_63 3196 817) (Block.part data20_64 0 3974))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_63 3196 817 (by decide +kernel)) (Block.ok.part holds20_64 0 3974 (by decide +kernel)))

theorem holds19_57 : Block.ok 16 data19_57 :=
  Block.pass (b := (Block.add (Block.part data20_62 2447 1566) (Block.part data20_63 0 3196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_62 2447 1566 (by decide +kernel)) (Block.ok.part holds20_63 0 3196 (by decide +kernel)))

theorem holds19_56 : Block.ok 16 data19_56 :=
  Block.pass (b := (Block.add (Block.part data20_61 1764 2249) (Block.part data20_62 0 2447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_61 1764 2249 (by decide +kernel)) (Block.ok.part holds20_62 0 2447 (by decide +kernel)))

theorem holds19_55 : Block.ok 16 data19_55 :=
  Block.pass (b := (Block.add (Block.part data20_60 1243 2769) (Block.part data20_61 0 1764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_60 1243 2769 (by decide +kernel)) (Block.ok.part holds20_61 0 1764 (by decide +kernel)))

theorem holds19_54 : Block.ok 16 data19_54 :=
  Block.pass (b := (Block.add (Block.part data20_59 599 3414) (Block.part data20_60 0 1243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_59 599 3414 (by decide +kernel)) (Block.ok.part holds20_60 0 1243 (by decide +kernel)))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part data20_57 3910 103) (Block.add data20_58 (Block.part data20_59 0 599)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_57 3910 103 (by decide +kernel)) (Block.ok.add holds20_58 (Block.ok.part holds20_59 0 599 (by decide +kernel))))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_56 3323 690) (Block.part data20_57 0 3910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_56 3323 690 (by decide +kernel)) (Block.ok.part holds20_57 0 3910 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part data20_55 2653 1360) (Block.part data20_56 0 3323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_55 2653 1360 (by decide +kernel)) (Block.ok.part holds20_56 0 3323 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_54 2033 1980) (Block.part data20_55 0 2653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_54 2033 1980 (by decide +kernel)) (Block.ok.part holds20_55 0 2653 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_53 1402 2611) (Block.part data20_54 0 2033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 1402 2611 (by decide +kernel)) (Block.ok.part holds20_54 0 2033 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_52 829 3184) (Block.part data20_53 0 1402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 829 3184 (by decide +kernel)) (Block.ok.part holds20_53 0 1402 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_51 263 3750) (Block.part data20_52 0 829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 263 3750 (by decide +kernel)) (Block.ok.part holds20_52 0 829 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_49 3661 352) (Block.add data20_50 (Block.part data20_51 0 263)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 3661 352 (by decide +kernel)) (Block.ok.add holds20_50 (Block.ok.part holds20_51 0 263 (by decide +kernel))))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_48 3031 982) (Block.part data20_49 0 3661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 3031 982 (by decide +kernel)) (Block.ok.part holds20_49 0 3661 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_47 2324 1689) (Block.part data20_48 0 3031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 2324 1689 (by decide +kernel)) (Block.ok.part holds20_48 0 3031 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_46 1715 2298) (Block.part data20_47 0 2324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 1715 2298 (by decide +kernel)) (Block.ok.part holds20_47 0 2324 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_45 1224 2789) (Block.part data20_46 0 1715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 1224 2789 (by decide +kernel)) (Block.ok.part holds20_46 0 1715 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_44 696 3317) (Block.part data20_45 0 1224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 696 3317 (by decide +kernel)) (Block.ok.part holds20_45 0 1224 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_43 106 3907) (Block.part data20_44 0 696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 106 3907 (by decide +kernel)) (Block.ok.part holds20_44 0 696 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_41 3678 335) (Block.add data20_42 (Block.part data20_43 0 106)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 3678 335 (by decide +kernel)) (Block.ok.add holds20_42 (Block.ok.part holds20_43 0 106 (by decide +kernel))))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_40 3146 866) (Block.part data20_41 0 3678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 3146 866 (by decide +kernel)) (Block.ok.part holds20_41 0 3678 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_39 2705 1308) (Block.part data20_40 0 3146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 2705 1308 (by decide +kernel)) (Block.ok.part holds20_40 0 3146 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_38 2176 1837) (Block.part data20_39 0 2705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 2176 1837 (by decide +kernel)) (Block.ok.part holds20_39 0 2705 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_37 1750 2263) (Block.part data20_38 0 2176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 1750 2263 (by decide +kernel)) (Block.ok.part holds20_38 0 2176 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_36 1356 2657) (Block.part data20_37 0 1750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 1356 2657 (by decide +kernel)) (Block.ok.part holds20_37 0 1750 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_35 970 3043) (Block.part data20_36 0 1356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 970 3043 (by decide +kernel)) (Block.ok.part holds20_36 0 1356 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_34 639 3374) (Block.part data20_35 0 970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 639 3374 (by decide +kernel)) (Block.ok.part holds20_35 0 970 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_33 325 3688) (Block.part data20_34 0 639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 325 3688 (by decide +kernel)) (Block.ok.part holds20_34 0 639 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_32 88 3925) (Block.part data20_33 0 325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 88 3925 (by decide +kernel)) (Block.ok.part holds20_33 0 325 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_30 3862 150) (Block.add data20_31 (Block.part data20_32 0 88)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 3862 150 (by decide +kernel)) (Block.ok.add holds20_31 (Block.ok.part holds20_32 0 88 (by decide +kernel))))
