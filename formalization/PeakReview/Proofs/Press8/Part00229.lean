module

public import PeakReview.Proofs.Press8.Part00223

/-! Terminal root 8. The kernel checks every transition on 145,742 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds32_67 : Block.ok 8 data32_67 :=
  Block.pass (b := (Block.add (Block.part data33_78 1856 2222) (Block.part data33_79 0 2389))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_78 1856 2222 (by decide +kernel)) (Block.ok.part holds33_79 0 2389 (by decide +kernel)))

theorem holds32_66 : Block.ok 8 data32_66 :=
  Block.pass (b := (Block.add (Block.part data33_77 1086 2992) (Block.part data33_78 0 1856))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_77 1086 2992 (by decide +kernel)) (Block.ok.part holds33_78 0 1856 (by decide +kernel)))

theorem holds32_65 : Block.ok 8 data32_65 :=
  Block.pass (b := (Block.add (Block.part data33_76 519 3559) (Block.part data33_77 0 1086))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_76 519 3559 (by decide +kernel)) (Block.ok.part holds33_77 0 1086 (by decide +kernel)))

theorem holds32_64 : Block.ok 8 data32_64 :=
  Block.pass (b := (Block.add (Block.part data33_74 4011 67) (Block.add data33_75 (Block.part data33_76 0 519)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_74 4011 67 (by decide +kernel)) (Block.ok.add holds33_75 (Block.ok.part holds33_76 0 519 (by decide +kernel))))

theorem holds32_63 : Block.ok 8 data32_63 :=
  Block.pass (b := (Block.add (Block.part data33_73 3467 611) (Block.part data33_74 0 4011))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_73 3467 611 (by decide +kernel)) (Block.ok.part holds33_74 0 4011 (by decide +kernel)))

theorem holds32_62 : Block.ok 8 data32_62 :=
  Block.pass (b := (Block.add (Block.part data33_72 2859 1219) (Block.part data33_73 0 3467))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_72 2859 1219 (by decide +kernel)) (Block.ok.part holds33_73 0 3467 (by decide +kernel)))

theorem holds32_61 : Block.ok 8 data32_61 :=
  Block.pass (b := (Block.add (Block.part data33_71 2257 1821) (Block.part data33_72 0 2859))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_71 2257 1821 (by decide +kernel)) (Block.ok.part holds33_72 0 2859 (by decide +kernel)))

theorem holds32_60 : Block.ok 8 data32_60 :=
  Block.pass (b := (Block.add (Block.part data33_70 1522 2556) (Block.part data33_71 0 2257))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_70 1522 2556 (by decide +kernel)) (Block.ok.part holds33_71 0 2257 (by decide +kernel)))

theorem holds32_59 : Block.ok 8 data32_59 :=
  Block.pass (b := (Block.add (Block.part data33_69 751 3327) (Block.part data33_70 0 1522))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_69 751 3327 (by decide +kernel)) (Block.ok.part holds33_70 0 1522 (by decide +kernel)))

theorem holds32_58 : Block.ok 8 data32_58 :=
  Block.pass (b := (Block.add (Block.part data33_67 4026 52) (Block.add data33_68 (Block.part data33_69 0 751)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_67 4026 52 (by decide +kernel)) (Block.ok.add holds33_68 (Block.ok.part holds33_69 0 751 (by decide +kernel))))

theorem holds32_57 : Block.ok 8 data32_57 :=
  Block.pass (b := (Block.add (Block.part data33_66 3218 860) (Block.part data33_67 0 4026))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_66 3218 860 (by decide +kernel)) (Block.ok.part holds33_67 0 4026 (by decide +kernel)))

theorem holds32_56 : Block.ok 8 data32_56 :=
  Block.pass (b := (Block.add (Block.part data33_65 2456 1622) (Block.part data33_66 0 3218))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_65 2456 1622 (by decide +kernel)) (Block.ok.part holds33_66 0 3218 (by decide +kernel)))

theorem holds32_55 : Block.ok 8 data32_55 :=
  Block.pass (b := (Block.add (Block.part data33_64 1628 2450) (Block.part data33_65 0 2456))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_64 1628 2450 (by decide +kernel)) (Block.ok.part holds33_65 0 2456 (by decide +kernel)))

theorem holds32_54 : Block.ok 8 data32_54 :=
  Block.pass (b := (Block.add (Block.part data33_63 838 3240) (Block.part data33_64 0 1628))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_63 838 3240 (by decide +kernel)) (Block.ok.part holds33_64 0 1628 (by decide +kernel)))

theorem holds32_53 : Block.ok 8 data32_53 :=
  Block.pass (b := (Block.add (Block.part data33_61 4037 41) (Block.add data33_62 (Block.part data33_63 0 838)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_61 4037 41 (by decide +kernel)) (Block.ok.add holds33_62 (Block.ok.part holds33_63 0 838 (by decide +kernel))))

theorem holds32_52 : Block.ok 8 data32_52 :=
  Block.pass (b := (Block.add (Block.part data33_60 3252 826) (Block.part data33_61 0 4037))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_60 3252 826 (by decide +kernel)) (Block.ok.part holds33_61 0 4037 (by decide +kernel)))

theorem holds32_51 : Block.ok 8 data32_51 :=
  Block.pass (b := (Block.add (Block.part data33_59 2421 1657) (Block.part data33_60 0 3252))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_59 2421 1657 (by decide +kernel)) (Block.ok.part holds33_60 0 3252 (by decide +kernel)))

theorem holds32_50 : Block.ok 8 data32_50 :=
  Block.pass (b := (Block.add (Block.part data33_58 1524 2554) (Block.part data33_59 0 2421))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_58 1524 2554 (by decide +kernel)) (Block.ok.part holds33_59 0 2421 (by decide +kernel)))

theorem holds32_49 : Block.ok 8 data32_49 :=
  Block.pass (b := (Block.add (Block.part data33_57 618 3460) (Block.part data33_58 0 1524))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_57 618 3460 (by decide +kernel)) (Block.ok.part holds33_58 0 1524 (by decide +kernel)))

theorem holds32_48 : Block.ok 8 data32_48 :=
  Block.pass (b := (Block.add (Block.part data33_55 3978 100) (Block.add data33_56 (Block.part data33_57 0 618)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_55 3978 100 (by decide +kernel)) (Block.ok.add holds33_56 (Block.ok.part holds33_57 0 618 (by decide +kernel))))

theorem holds32_47 : Block.ok 8 data32_47 :=
  Block.pass (b := (Block.add (Block.part data33_54 3208 870) (Block.part data33_55 0 3978))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_54 3208 870 (by decide +kernel)) (Block.ok.part holds33_55 0 3978 (by decide +kernel)))

theorem holds32_46 : Block.ok 8 data32_46 :=
  Block.pass (b := (Block.add (Block.part data33_53 2551 1527) (Block.part data33_54 0 3208))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_53 2551 1527 (by decide +kernel)) (Block.ok.part holds33_54 0 3208 (by decide +kernel)))

theorem holds32_45 : Block.ok 8 data32_45 :=
  Block.pass (b := (Block.add (Block.part data33_52 1973 2105) (Block.part data33_53 0 2551))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_52 1973 2105 (by decide +kernel)) (Block.ok.part holds33_53 0 2551 (by decide +kernel)))

theorem holds32_44 : Block.ok 8 data32_44 :=
  Block.pass (b := (Block.add (Block.part data33_51 1374 2704) (Block.part data33_52 0 1973))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_51 1374 2704 (by decide +kernel)) (Block.ok.part holds33_52 0 1973 (by decide +kernel)))

theorem holds32_43 : Block.ok 8 data32_43 :=
  Block.pass (b := (Block.add (Block.part data33_50 696 3382) (Block.part data33_51 0 1374))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_50 696 3382 (by decide +kernel)) (Block.ok.part holds33_51 0 1374 (by decide +kernel)))

theorem holds32_42 : Block.ok 8 data32_42 :=
  Block.pass (b := (Block.add (Block.part data33_49 131 3947) (Block.part data33_50 0 696))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_49 131 3947 (by decide +kernel)) (Block.ok.part holds33_50 0 696 (by decide +kernel)))

theorem holds32_41 : Block.ok 8 data32_41 :=
  Block.pass (b := (Block.add (Block.part data33_47 3525 553) (Block.add data33_48 (Block.part data33_49 0 131)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_47 3525 553 (by decide +kernel)) (Block.ok.add holds33_48 (Block.ok.part holds33_49 0 131 (by decide +kernel))))

theorem holds32_40 : Block.ok 8 data32_40 :=
  Block.pass (b := (Block.add (Block.part data33_46 2821 1257) (Block.part data33_47 0 3525))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_46 2821 1257 (by decide +kernel)) (Block.ok.part holds33_47 0 3525 (by decide +kernel)))

theorem holds32_39 : Block.ok 8 data32_39 :=
  Block.pass (b := (Block.add (Block.part data33_45 2091 1987) (Block.part data33_46 0 2821))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_45 2091 1987 (by decide +kernel)) (Block.ok.part holds33_46 0 2821 (by decide +kernel)))

theorem holds32_38 : Block.ok 8 data32_38 :=
  Block.pass (b := (Block.add (Block.part data33_44 1458 2620) (Block.part data33_45 0 2091))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_44 1458 2620 (by decide +kernel)) (Block.ok.part holds33_45 0 2091 (by decide +kernel)))

theorem holds32_37 : Block.ok 8 data32_37 :=
  Block.pass (b := (Block.add (Block.part data33_43 749 3329) (Block.part data33_44 0 1458))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_43 749 3329 (by decide +kernel)) (Block.ok.part holds33_44 0 1458 (by decide +kernel)))

theorem holds32_36 : Block.ok 8 data32_36 :=
  Block.pass (b := (Block.add (Block.part data33_42 74 4004) (Block.part data33_43 0 749))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_42 74 4004 (by decide +kernel)) (Block.ok.part holds33_43 0 749 (by decide +kernel)))

theorem holds32_35 : Block.ok 8 data32_35 :=
  Block.pass (b := (Block.add (Block.part data33_40 3510 568) (Block.add data33_41 (Block.part data33_42 0 74)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_40 3510 568 (by decide +kernel)) (Block.ok.add holds33_41 (Block.ok.part holds33_42 0 74 (by decide +kernel))))

theorem holds32_34 : Block.ok 8 data32_34 :=
  Block.pass (b := (Block.add (Block.part data33_39 2895 1183) (Block.part data33_40 0 3510))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_39 2895 1183 (by decide +kernel)) (Block.ok.part holds33_40 0 3510 (by decide +kernel)))

theorem holds32_33 : Block.ok 8 data32_33 :=
  Block.pass (b := (Block.add (Block.part data33_38 2239 1839) (Block.part data33_39 0 2895))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_38 2239 1839 (by decide +kernel)) (Block.ok.part holds33_39 0 2895 (by decide +kernel)))

theorem holds32_32 : Block.ok 8 data32_32 :=
  Block.pass (b := (Block.add (Block.part data33_37 1640 2438) (Block.part data33_38 0 2239))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_37 1640 2438 (by decide +kernel)) (Block.ok.part holds33_38 0 2239 (by decide +kernel)))
