module

public import PeakReview.Proofs.Edge16S086.Part00041

/-! Terminal root 16. The kernel checks every transition on 167,895 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_62 : Block.ok 16 data18_62 :=
  Block.pass (b := (Block.add (Block.part data19_72 2152 1862) (Block.part data19_73 0 2902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_72 2152 1862 (by decide +kernel)) (Block.ok.part holds19_73 0 2902 (by decide +kernel)))

theorem holds18_61 : Block.ok 16 data18_61 :=
  Block.pass (b := (Block.add (Block.part data19_71 1556 2458) (Block.part data19_72 0 2152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_71 1556 2458 (by decide +kernel)) (Block.ok.part holds19_72 0 2152 (by decide +kernel)))

theorem holds18_60 : Block.ok 16 data18_60 :=
  Block.pass (b := (Block.add (Block.part data19_70 920 3094) (Block.part data19_71 0 1556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_70 920 3094 (by decide +kernel)) (Block.ok.part holds19_71 0 1556 (by decide +kernel)))

theorem holds18_59 : Block.ok 16 data18_59 :=
  Block.pass (b := (Block.add (Block.part data19_69 212 3802) (Block.part data19_70 0 920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_69 212 3802 (by decide +kernel)) (Block.ok.part holds19_70 0 920 (by decide +kernel)))

theorem holds18_58 : Block.ok 16 data18_58 :=
  Block.pass (b := (Block.add (Block.part data19_67 3455 559) (Block.add data19_68 (Block.part data19_69 0 212)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_67 3455 559 (by decide +kernel)) (Block.ok.add holds19_68 (Block.ok.part holds19_69 0 212 (by decide +kernel))))

theorem holds18_57 : Block.ok 16 data18_57 :=
  Block.pass (b := (Block.add (Block.part data19_66 2643 1371) (Block.part data19_67 0 3455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_66 2643 1371 (by decide +kernel)) (Block.ok.part holds19_67 0 3455 (by decide +kernel)))

theorem holds18_56 : Block.ok 16 data18_56 :=
  Block.pass (b := (Block.add (Block.part data19_65 1908 2106) (Block.part data19_66 0 2643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_65 1908 2106 (by decide +kernel)) (Block.ok.part holds19_66 0 2643 (by decide +kernel)))

theorem holds18_55 : Block.ok 16 data18_55 :=
  Block.pass (b := (Block.add (Block.part data19_64 1109 2905) (Block.part data19_65 0 1908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_64 1109 2905 (by decide +kernel)) (Block.ok.part holds19_65 0 1908 (by decide +kernel)))

theorem holds18_54 : Block.ok 16 data18_54 :=
  Block.pass (b := (Block.add (Block.part data19_63 559 3456) (Block.part data19_64 0 1109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_63 559 3456 (by decide +kernel)) (Block.ok.part holds19_64 0 1109 (by decide +kernel)))

theorem holds18_53 : Block.ok 16 data18_53 :=
  Block.pass (b := (Block.add (Block.part data19_61 3879 135) (Block.add data19_62 (Block.part data19_63 0 559)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_61 3879 135 (by decide +kernel)) (Block.ok.add holds19_62 (Block.ok.part holds19_63 0 559 (by decide +kernel))))

theorem holds18_52 : Block.ok 16 data18_52 :=
  Block.pass (b := (Block.add (Block.part data19_60 3231 783) (Block.part data19_61 0 3879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_60 3231 783 (by decide +kernel)) (Block.ok.part holds19_61 0 3879 (by decide +kernel)))

theorem holds18_51 : Block.ok 16 data18_51 :=
  Block.pass (b := (Block.add (Block.part data19_59 2563 1451) (Block.part data19_60 0 3231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_59 2563 1451 (by decide +kernel)) (Block.ok.part holds19_60 0 3231 (by decide +kernel)))

theorem holds18_50 : Block.ok 16 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_58 1855 2160) (Block.part data19_59 0 2563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_58 1855 2160 (by decide +kernel)) (Block.ok.part holds19_59 0 2563 (by decide +kernel)))

theorem holds18_49 : Block.ok 16 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_57 1065 2949) (Block.part data19_58 0 1855))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_57 1065 2949 (by decide +kernel)) (Block.ok.part holds19_58 0 1855 (by decide +kernel)))

theorem holds18_48 : Block.ok 16 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_56 264 3750) (Block.part data19_57 0 1065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_56 264 3750 (by decide +kernel)) (Block.ok.part holds19_57 0 1065 (by decide +kernel)))

theorem holds18_47 : Block.ok 16 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_54 3536 478) (Block.add data19_55 (Block.part data19_56 0 264)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_54 3536 478 (by decide +kernel)) (Block.ok.add holds19_55 (Block.ok.part holds19_56 0 264 (by decide +kernel))))

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_53 2807 1208) (Block.part data19_54 0 3536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_53 2807 1208 (by decide +kernel)) (Block.ok.part holds19_54 0 3536 (by decide +kernel)))

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_52 2060 1954) (Block.part data19_53 0 2807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 2060 1954 (by decide +kernel)) (Block.ok.part holds19_53 0 2807 (by decide +kernel)))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_51 1312 2702) (Block.part data19_52 0 2060))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 1312 2702 (by decide +kernel)) (Block.ok.part holds19_52 0 2060 (by decide +kernel)))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_50 735 3279) (Block.part data19_51 0 1312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 735 3279 (by decide +kernel)) (Block.ok.part holds19_51 0 1312 (by decide +kernel)))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_49 89 3925) (Block.part data19_50 0 735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 89 3925 (by decide +kernel)) (Block.ok.part holds19_50 0 735 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_47 3486 528) (Block.add data19_48 (Block.part data19_49 0 89)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 3486 528 (by decide +kernel)) (Block.ok.add holds19_48 (Block.ok.part holds19_49 0 89 (by decide +kernel))))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_46 2886 1128) (Block.part data19_47 0 3486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 2886 1128 (by decide +kernel)) (Block.ok.part holds19_47 0 3486 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_45 2221 1793) (Block.part data19_46 0 2886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 2221 1793 (by decide +kernel)) (Block.ok.part holds19_46 0 2886 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_44 1478 2536) (Block.part data19_45 0 2221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 1478 2536 (by decide +kernel)) (Block.ok.part holds19_45 0 2221 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_43 730 3285) (Block.part data19_44 0 1478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 730 3285 (by decide +kernel)) (Block.ok.part holds19_44 0 1478 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_42 39 3975) (Block.part data19_43 0 730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 39 3975 (by decide +kernel)) (Block.ok.part holds19_43 0 730 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_40 3266 748) (Block.add data19_41 (Block.part data19_42 0 39)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 3266 748 (by decide +kernel)) (Block.ok.add holds19_41 (Block.ok.part holds19_42 0 39 (by decide +kernel))))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_39 2396 1619) (Block.part data19_40 0 3266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 2396 1619 (by decide +kernel)) (Block.ok.part holds19_40 0 3266 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_38 1449 2565) (Block.part data19_39 0 2396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 1449 2565 (by decide +kernel)) (Block.ok.part holds19_39 0 2396 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_37 665 3349) (Block.part data19_38 0 1449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 665 3349 (by decide +kernel)) (Block.ok.part holds19_38 0 1449 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_35 3984 30) (Block.add data19_36 (Block.part data19_37 0 665)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 3984 30 (by decide +kernel)) (Block.ok.add holds19_36 (Block.ok.part holds19_37 0 665 (by decide +kernel))))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_34 3360 655) (Block.part data19_35 0 3984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 3360 655 (by decide +kernel)) (Block.ok.part holds19_35 0 3984 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_33 2633 1381) (Block.part data19_34 0 3360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 2633 1381 (by decide +kernel)) (Block.ok.part holds19_34 0 3360 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_32 1985 2029) (Block.part data19_33 0 2633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 1985 2029 (by decide +kernel)) (Block.ok.part holds19_33 0 2633 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_31 1318 2696) (Block.part data19_32 0 1985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 1318 2696 (by decide +kernel)) (Block.ok.part holds19_32 0 1985 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_30 548 3466) (Block.part data19_31 0 1318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 548 3466 (by decide +kernel)) (Block.ok.part holds19_31 0 1318 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_28 3908 106) (Block.add data19_29 (Block.part data19_30 0 548)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 3908 106 (by decide +kernel)) (Block.ok.add holds19_29 (Block.ok.part holds19_30 0 548 (by decide +kernel))))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_27 3148 866) (Block.part data19_28 0 3908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 3148 866 (by decide +kernel)) (Block.ok.part holds19_28 0 3908 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_26 2341 1673) (Block.part data19_27 0 3148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 2341 1673 (by decide +kernel)) (Block.ok.part holds19_27 0 3148 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_25 1658 2356) (Block.part data19_26 0 2341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 1658 2356 (by decide +kernel)) (Block.ok.part holds19_26 0 2341 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_24 850 3165) (Block.part data19_25 0 1658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 850 3165 (by decide +kernel)) (Block.ok.part holds19_25 0 1658 (by decide +kernel)))
