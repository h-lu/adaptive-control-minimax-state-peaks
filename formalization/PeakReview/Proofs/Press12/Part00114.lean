module

public import PeakReview.Proofs.Press12.Part00108

/-! Terminal root 12. The kernel checks every transition on 146,630 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds36_78 : Block.ok 12 data36_78 :=
  Block.pass (b := (Block.add (Block.part data37_83 941 3155) (Block.part data37_84 0 1089))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_83 941 3155 (by decide +kernel)) (Block.ok.part holds37_84 0 1089 (by decide +kernel)))

theorem holds36_77 : Block.ok 12 data36_77 :=
  Block.pass (b := (Block.add (Block.part data37_82 766 3330) (Block.part data37_83 0 941))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_82 766 3330 (by decide +kernel)) (Block.ok.part holds37_83 0 941 (by decide +kernel)))

theorem holds36_76 : Block.ok 12 data36_76 :=
  Block.pass (b := (Block.add (Block.part data37_81 677 3418) (Block.part data37_82 0 766))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_81 677 3418 (by decide +kernel)) (Block.ok.part holds37_82 0 766 (by decide +kernel)))

theorem holds36_75 : Block.ok 12 data36_75 :=
  Block.pass (b := (Block.add (Block.part data37_80 363 3733) (Block.part data37_81 0 677))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_80 363 3733 (by decide +kernel)) (Block.ok.part holds37_81 0 677 (by decide +kernel)))

theorem holds36_74 : Block.ok 12 data36_74 :=
  Block.pass (b := (Block.add (Block.part data37_79 101 3995) (Block.part data37_80 0 363))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_79 101 3995 (by decide +kernel)) (Block.ok.part holds37_80 0 363 (by decide +kernel)))

theorem holds36_73 : Block.ok 12 data36_73 :=
  Block.pass (b := (Block.add (Block.part data37_77 3976 120) (Block.add data37_78 (Block.part data37_79 0 101)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_77 3976 120 (by decide +kernel)) (Block.ok.add holds37_78 (Block.ok.part holds37_79 0 101 (by decide +kernel))))

theorem holds36_72 : Block.ok 12 data36_72 :=
  Block.pass (b := (Block.add (Block.part data37_76 3901 195) (Block.part data37_77 0 3976))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_76 3901 195 (by decide +kernel)) (Block.ok.part holds37_77 0 3976 (by decide +kernel)))

theorem holds36_71 : Block.ok 12 data36_71 :=
  Block.pass (b := (Block.add (Block.part data37_75 3915 181) (Block.part data37_76 0 3901))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_75 3915 181 (by decide +kernel)) (Block.ok.part holds37_76 0 3901 (by decide +kernel)))

theorem holds36_70 : Block.ok 12 data36_70 :=
  Block.pass (b := (Block.add (Block.part data37_74 3953 143) (Block.part data37_75 0 3915))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_74 3953 143 (by decide +kernel)) (Block.ok.part holds37_75 0 3915 (by decide +kernel)))

theorem holds36_69 : Block.ok 12 data36_69 :=
  Block.pass (b := (Block.add (Block.part data37_73 4035 61) (Block.part data37_74 0 3953))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_73 4035 61 (by decide +kernel)) (Block.ok.part holds37_74 0 3953 (by decide +kernel)))

theorem holds36_68 : Block.ok 12 data36_68 :=
  Block.pass (b := (Block.part data37_73 41 3994)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_73 41 3994 (by decide +kernel))

theorem holds36_67 : Block.ok 12 data36_67 :=
  Block.pass (b := (Block.add (Block.part data37_72 170 3926) (Block.part data37_73 0 41))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_72 170 3926 (by decide +kernel)) (Block.ok.part holds37_73 0 41 (by decide +kernel)))

theorem holds36_66 : Block.ok 12 data36_66 :=
  Block.pass (b := (Block.add (Block.part data37_71 183 3913) (Block.part data37_72 0 170))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_71 183 3913 (by decide +kernel)) (Block.ok.part holds37_72 0 170 (by decide +kernel)))

theorem holds36_65 : Block.ok 12 data36_65 :=
  Block.pass (b := (Block.add (Block.part data37_70 30 4066) (Block.part data37_71 0 183))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_70 30 4066 (by decide +kernel)) (Block.ok.part holds37_71 0 183 (by decide +kernel)))

theorem holds36_64 : Block.ok 12 data36_64 :=
  Block.pass (b := (Block.add (Block.part data37_68 3922 174) (Block.add data37_69 (Block.part data37_70 0 30)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_68 3922 174 (by decide +kernel)) (Block.ok.add holds37_69 (Block.ok.part holds37_70 0 30 (by decide +kernel))))

theorem holds36_63 : Block.ok 12 data36_63 :=
  Block.pass (b := (Block.add (Block.part data37_67 3639 457) (Block.part data37_68 0 3922))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_67 3639 457 (by decide +kernel)) (Block.ok.part holds37_68 0 3922 (by decide +kernel)))

theorem holds36_62 : Block.ok 12 data36_62 :=
  Block.pass (b := (Block.add (Block.part data37_66 3106 990) (Block.part data37_67 0 3639))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_66 3106 990 (by decide +kernel)) (Block.ok.part holds37_67 0 3639 (by decide +kernel)))

theorem holds36_61 : Block.ok 12 data36_61 :=
  Block.pass (b := (Block.add (Block.part data37_65 2757 1339) (Block.part data37_66 0 3106))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_65 2757 1339 (by decide +kernel)) (Block.ok.part holds37_66 0 3106 (by decide +kernel)))

theorem holds36_60 : Block.ok 12 data36_60 :=
  Block.pass (b := (Block.add (Block.part data37_64 2422 1673) (Block.part data37_65 0 2757))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_64 2422 1673 (by decide +kernel)) (Block.ok.part holds37_65 0 2757 (by decide +kernel)))

theorem holds36_59 : Block.ok 12 data36_59 :=
  Block.pass (b := (Block.add (Block.part data37_63 2037 2059) (Block.part data37_64 0 2422))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_63 2037 2059 (by decide +kernel)) (Block.ok.part holds37_64 0 2422 (by decide +kernel)))

theorem holds36_58 : Block.ok 12 data36_58 :=
  Block.pass (b := (Block.add (Block.part data37_62 1670 2426) (Block.part data37_63 0 2037))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_62 1670 2426 (by decide +kernel)) (Block.ok.part holds37_63 0 2037 (by decide +kernel)))

theorem holds36_57 : Block.ok 12 data36_57 :=
  Block.pass (b := (Block.add (Block.part data37_61 1333 2763) (Block.part data37_62 0 1670))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_61 1333 2763 (by decide +kernel)) (Block.ok.part holds37_62 0 1670 (by decide +kernel)))

theorem holds36_56 : Block.ok 12 data36_56 :=
  Block.pass (b := (Block.add (Block.part data37_60 1002 3094) (Block.part data37_61 0 1333))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_60 1002 3094 (by decide +kernel)) (Block.ok.part holds37_61 0 1333 (by decide +kernel)))

theorem holds36_55 : Block.ok 12 data36_55 :=
  Block.pass (b := (Block.add (Block.part data37_59 578 3518) (Block.part data37_60 0 1002))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_59 578 3518 (by decide +kernel)) (Block.ok.part holds37_60 0 1002 (by decide +kernel)))

theorem holds36_54 : Block.ok 12 data36_54 :=
  Block.pass (b := (Block.add (Block.part data37_58 365 3731) (Block.part data37_59 0 578))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_58 365 3731 (by decide +kernel)) (Block.ok.part holds37_59 0 578 (by decide +kernel)))

theorem holds36_53 : Block.ok 12 data36_53 :=
  Block.pass (b := (Block.add (Block.part data37_57 52 4044) (Block.part data37_58 0 365))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_57 52 4044 (by decide +kernel)) (Block.ok.part holds37_58 0 365 (by decide +kernel)))

theorem holds36_52 : Block.ok 12 data36_52 :=
  Block.pass (b := (Block.add (Block.part data37_55 3864 232) (Block.add data37_56 (Block.part data37_57 0 52)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_55 3864 232 (by decide +kernel)) (Block.ok.add holds37_56 (Block.ok.part holds37_57 0 52 (by decide +kernel))))

theorem holds36_51 : Block.ok 12 data36_51 :=
  Block.pass (b := (Block.add (Block.part data37_54 3518 578) (Block.part data37_55 0 3864))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_54 3518 578 (by decide +kernel)) (Block.ok.part holds37_55 0 3864 (by decide +kernel)))

theorem holds36_50 : Block.ok 12 data36_50 :=
  Block.pass (b := (Block.add (Block.part data37_53 3076 1020) (Block.part data37_54 0 3518))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_53 3076 1020 (by decide +kernel)) (Block.ok.part holds37_54 0 3518 (by decide +kernel)))

theorem holds36_49 : Block.ok 12 data36_49 :=
  Block.pass (b := (Block.add (Block.part data37_52 2580 1516) (Block.part data37_53 0 3076))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_52 2580 1516 (by decide +kernel)) (Block.ok.part holds37_53 0 3076 (by decide +kernel)))

theorem holds36_48 : Block.ok 12 data36_48 :=
  Block.pass (b := (Block.add (Block.part data37_51 2096 2000) (Block.part data37_52 0 2580))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_51 2096 2000 (by decide +kernel)) (Block.ok.part holds37_52 0 2580 (by decide +kernel)))

theorem holds36_47 : Block.ok 12 data36_47 :=
  Block.pass (b := (Block.add (Block.part data37_50 1718 2378) (Block.part data37_51 0 2096))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_50 1718 2378 (by decide +kernel)) (Block.ok.part holds37_51 0 2096 (by decide +kernel)))

theorem holds36_46 : Block.ok 12 data36_46 :=
  Block.pass (b := (Block.add (Block.part data37_49 1315 2781) (Block.part data37_50 0 1718))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_49 1315 2781 (by decide +kernel)) (Block.ok.part holds37_50 0 1718 (by decide +kernel)))

theorem holds36_45 : Block.ok 12 data36_45 :=
  Block.pass (b := (Block.add (Block.part data37_48 1006 3089) (Block.part data37_49 0 1315))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_48 1006 3089 (by decide +kernel)) (Block.ok.part holds37_49 0 1315 (by decide +kernel)))

theorem holds36_44 : Block.ok 12 data36_44 :=
  Block.pass (b := (Block.add (Block.part data37_47 691 3405) (Block.part data37_48 0 1006))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_47 691 3405 (by decide +kernel)) (Block.ok.part holds37_48 0 1006 (by decide +kernel)))

theorem holds36_43 : Block.ok 12 data36_43 :=
  Block.pass (b := (Block.add (Block.part data37_46 579 3517) (Block.part data37_47 0 691))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_46 579 3517 (by decide +kernel)) (Block.ok.part holds37_47 0 691 (by decide +kernel)))
