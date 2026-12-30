module

public import PeakReview.Proofs.Edge16S023.Part00048

/-! Terminal root 16. The kernel checks every transition on 168,265 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_65 : Block.ok 16 data19_65 :=
  Block.pass (b := (Block.add (Block.part data20_73 1910 2077) (Block.part data20_74 0 2453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_73 1910 2077 (by decide +kernel)) (Block.ok.part holds20_74 0 2453 (by decide +kernel)))

theorem holds19_64 : Block.ok 16 data19_64 :=
  Block.pass (b := (Block.add (Block.part data20_72 1234 2753) (Block.part data20_73 0 1910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_72 1234 2753 (by decide +kernel)) (Block.ok.part holds20_73 0 1910 (by decide +kernel)))

theorem holds19_63 : Block.ok 16 data19_63 :=
  Block.pass (b := (Block.add (Block.part data20_71 627 3361) (Block.part data20_72 0 1234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_71 627 3361 (by decide +kernel)) (Block.ok.part holds20_72 0 1234 (by decide +kernel)))

theorem holds19_62 : Block.ok 16 data19_62 :=
  Block.pass (b := (Block.add (Block.part data20_70 1 3986) (Block.part data20_71 0 627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_70 1 3986 (by decide +kernel)) (Block.ok.part holds20_71 0 627 (by decide +kernel)))

theorem holds19_61 : Block.ok 16 data19_61 :=
  Block.pass (b := (Block.add (Block.part data20_68 3289 698) (Block.add data20_69 (Block.part data20_70 0 1)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_68 3289 698 (by decide +kernel)) (Block.ok.add holds20_69 (Block.ok.part holds20_70 0 1 (by decide +kernel))))

theorem holds19_60 : Block.ok 16 data19_60 :=
  Block.pass (b := (Block.add (Block.part data20_67 2493 1494) (Block.part data20_68 0 3289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_67 2493 1494 (by decide +kernel)) (Block.ok.part holds20_68 0 3289 (by decide +kernel)))

theorem holds19_59 : Block.ok 16 data19_59 :=
  Block.pass (b := (Block.add (Block.part data20_66 1768 2219) (Block.part data20_67 0 2493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_66 1768 2219 (by decide +kernel)) (Block.ok.part holds20_67 0 2493 (by decide +kernel)))

theorem holds19_58 : Block.ok 16 data19_58 :=
  Block.pass (b := (Block.add (Block.part data20_65 1073 2914) (Block.part data20_66 0 1768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_65 1073 2914 (by decide +kernel)) (Block.ok.part holds20_66 0 1768 (by decide +kernel)))

theorem holds19_57 : Block.ok 16 data19_57 :=
  Block.pass (b := (Block.add (Block.part data20_64 477 3511) (Block.part data20_65 0 1073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_64 477 3511 (by decide +kernel)) (Block.ok.part holds20_65 0 1073 (by decide +kernel)))

theorem holds19_56 : Block.ok 16 data19_56 :=
  Block.pass (b := (Block.add (Block.part data20_62 3663 324) (Block.add data20_63 (Block.part data20_64 0 477)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_62 3663 324 (by decide +kernel)) (Block.ok.add holds20_63 (Block.ok.part holds20_64 0 477 (by decide +kernel))))

theorem holds19_55 : Block.ok 16 data19_55 :=
  Block.pass (b := (Block.add (Block.part data20_61 2941 1046) (Block.part data20_62 0 3663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_61 2941 1046 (by decide +kernel)) (Block.ok.part holds20_62 0 3663 (by decide +kernel)))

theorem holds19_54 : Block.ok 16 data19_54 :=
  Block.pass (b := (Block.add (Block.part data20_60 2275 1712) (Block.part data20_61 0 2941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_60 2275 1712 (by decide +kernel)) (Block.ok.part holds20_61 0 2941 (by decide +kernel)))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part data20_59 1516 2471) (Block.part data20_60 0 2275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_59 1516 2471 (by decide +kernel)) (Block.ok.part holds20_60 0 2275 (by decide +kernel)))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_58 640 3348) (Block.part data20_59 0 1516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_58 640 3348 (by decide +kernel)) (Block.ok.part holds20_59 0 1516 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part data20_56 3820 167) (Block.add data20_57 (Block.part data20_58 0 640)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_56 3820 167 (by decide +kernel)) (Block.ok.add holds20_57 (Block.ok.part holds20_58 0 640 (by decide +kernel))))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_55 3064 923) (Block.part data20_56 0 3820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_55 3064 923 (by decide +kernel)) (Block.ok.part holds20_56 0 3820 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_54 2138 1849) (Block.part data20_55 0 3064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_54 2138 1849 (by decide +kernel)) (Block.ok.part holds20_55 0 3064 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_53 1376 2611) (Block.part data20_54 0 2138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 1376 2611 (by decide +kernel)) (Block.ok.part holds20_54 0 2138 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_52 644 3343) (Block.part data20_53 0 1376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 644 3343 (by decide +kernel)) (Block.ok.part holds20_53 0 1376 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_50 3949 38) (Block.add data20_51 (Block.part data20_52 0 644)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 3949 38 (by decide +kernel)) (Block.ok.add holds20_51 (Block.ok.part holds20_52 0 644 (by decide +kernel))))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_49 3519 468) (Block.part data20_50 0 3949))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 3519 468 (by decide +kernel)) (Block.ok.part holds20_50 0 3949 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_48 3003 984) (Block.part data20_49 0 3519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 3003 984 (by decide +kernel)) (Block.ok.part holds20_49 0 3519 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_47 2446 1541) (Block.part data20_48 0 3003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 2446 1541 (by decide +kernel)) (Block.ok.part holds20_48 0 3003 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_46 1841 2146) (Block.part data20_47 0 2446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 1841 2146 (by decide +kernel)) (Block.ok.part holds20_47 0 2446 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_45 1000 2988) (Block.part data20_46 0 1841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 1000 2988 (by decide +kernel)) (Block.ok.part holds20_46 0 1841 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_44 408 3579) (Block.part data20_45 0 1000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 408 3579 (by decide +kernel)) (Block.ok.part holds20_45 0 1000 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_42 3750 237) (Block.add data20_43 (Block.part data20_44 0 408)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 3750 237 (by decide +kernel)) (Block.ok.add holds20_43 (Block.ok.part holds20_44 0 408 (by decide +kernel))))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_41 3073 914) (Block.part data20_42 0 3750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 3073 914 (by decide +kernel)) (Block.ok.part holds20_42 0 3750 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_40 2281 1706) (Block.part data20_41 0 3073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 2281 1706 (by decide +kernel)) (Block.ok.part holds20_41 0 3073 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_39 1641 2346) (Block.part data20_40 0 2281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 1641 2346 (by decide +kernel)) (Block.ok.part holds20_40 0 2281 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_38 1039 2949) (Block.part data20_39 0 1641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 1039 2949 (by decide +kernel)) (Block.ok.part holds20_39 0 1641 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_37 463 3524) (Block.part data20_38 0 1039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 463 3524 (by decide +kernel)) (Block.ok.part holds20_38 0 1039 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_35 3850 137) (Block.add data20_36 (Block.part data20_37 0 463)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 3850 137 (by decide +kernel)) (Block.ok.add holds20_36 (Block.ok.part holds20_37 0 463 (by decide +kernel))))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_34 3242 745) (Block.part data20_35 0 3850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 3242 745 (by decide +kernel)) (Block.ok.part holds20_35 0 3850 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_33 2764 1223) (Block.part data20_34 0 3242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 2764 1223 (by decide +kernel)) (Block.ok.part holds20_34 0 3242 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_32 2311 1677) (Block.part data20_33 0 2764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 2311 1677 (by decide +kernel)) (Block.ok.part holds20_33 0 2764 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_31 1744 2243) (Block.part data20_32 0 2311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 1744 2243 (by decide +kernel)) (Block.ok.part holds20_32 0 2311 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_30 1276 2711) (Block.part data20_31 0 1744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 1276 2711 (by decide +kernel)) (Block.ok.part holds20_31 0 1744 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_29 787 3200) (Block.part data20_30 0 1276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 787 3200 (by decide +kernel)) (Block.ok.part holds20_30 0 1276 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_28 363 3624) (Block.part data20_29 0 787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 363 3624 (by decide +kernel)) (Block.ok.part holds20_29 0 787 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_26 3946 41) (Block.add data20_27 (Block.part data20_28 0 363)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 3946 41 (by decide +kernel)) (Block.ok.add holds20_27 (Block.ok.part holds20_28 0 363 (by decide +kernel))))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_25 3748 240) (Block.part data20_26 0 3946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 3748 240 (by decide +kernel)) (Block.ok.part holds20_26 0 3946 (by decide +kernel)))
