module

public import PeakReview.Proofs.Edge16S023.Part00034

/-! Terminal root 16. The kernel checks every transition on 167,530 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 3552 463) (Block.part data22_2 0 3351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3552 463 (by decide +kernel)) (Block.ok.part holds22_2 0 3351 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3776 239) (Block.part data22_1 0 3552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3776 239 (by decide +kernel)) (Block.ok.part holds22_1 0 3552 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3776)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3776 (by decide +kernel))

theorem holds20_77 : Block.ok 16 data20_77 :=
  Block.pass (b := (Block.part data21_75 483 3528)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_75 483 3528 (by decide +kernel))

theorem holds20_76 : Block.ok 16 data20_76 :=
  Block.pass (b := (Block.add (Block.part data21_74 925 3086) (Block.part data21_75 0 483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_74 925 3086 (by decide +kernel)) (Block.ok.part holds21_75 0 483 (by decide +kernel)))

theorem holds20_75 : Block.ok 16 data20_75 :=
  Block.pass (b := (Block.add (Block.part data21_73 1265 2745) (Block.part data21_74 0 925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_73 1265 2745 (by decide +kernel)) (Block.ok.part holds21_74 0 925 (by decide +kernel)))

theorem holds20_74 : Block.ok 16 data20_74 :=
  Block.pass (b := (Block.add (Block.part data21_72 1692 2319) (Block.part data21_73 0 1265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_72 1692 2319 (by decide +kernel)) (Block.ok.part holds21_73 0 1265 (by decide +kernel)))

theorem holds20_73 : Block.ok 16 data20_73 :=
  Block.pass (b := (Block.add (Block.part data21_71 2038 1973) (Block.part data21_72 0 1692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_71 2038 1973 (by decide +kernel)) (Block.ok.part holds21_72 0 1692 (by decide +kernel)))

theorem holds20_72 : Block.ok 16 data20_72 :=
  Block.pass (b := (Block.add (Block.part data21_70 2214 1796) (Block.part data21_71 0 2038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_70 2214 1796 (by decide +kernel)) (Block.ok.part holds21_71 0 2038 (by decide +kernel)))

theorem holds20_71 : Block.ok 16 data20_71 :=
  Block.pass (b := (Block.add (Block.part data21_69 2447 1564) (Block.part data21_70 0 2214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_69 2447 1564 (by decide +kernel)) (Block.ok.part holds21_70 0 2214 (by decide +kernel)))

theorem holds20_70 : Block.ok 16 data20_70 :=
  Block.pass (b := (Block.add (Block.part data21_68 2645 1366) (Block.part data21_69 0 2447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_68 2645 1366 (by decide +kernel)) (Block.ok.part holds21_69 0 2447 (by decide +kernel)))

theorem holds20_69 : Block.ok 16 data20_69 :=
  Block.pass (b := (Block.add (Block.part data21_67 2791 1219) (Block.part data21_68 0 2645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_67 2791 1219 (by decide +kernel)) (Block.ok.part holds21_68 0 2645 (by decide +kernel)))

theorem holds20_68 : Block.ok 16 data20_68 :=
  Block.pass (b := (Block.add (Block.part data21_66 2895 1116) (Block.part data21_67 0 2791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_66 2895 1116 (by decide +kernel)) (Block.ok.part holds21_67 0 2791 (by decide +kernel)))

theorem holds20_67 : Block.ok 16 data20_67 :=
  Block.pass (b := (Block.add (Block.part data21_65 3069 942) (Block.part data21_66 0 2895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_65 3069 942 (by decide +kernel)) (Block.ok.part holds21_66 0 2895 (by decide +kernel)))

theorem holds20_66 : Block.ok 16 data20_66 :=
  Block.pass (b := (Block.add (Block.part data21_64 3211 799) (Block.part data21_65 0 3069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_64 3211 799 (by decide +kernel)) (Block.ok.part holds21_65 0 3069 (by decide +kernel)))

theorem holds20_65 : Block.ok 16 data20_65 :=
  Block.pass (b := (Block.add (Block.part data21_63 3373 638) (Block.part data21_64 0 3211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_63 3373 638 (by decide +kernel)) (Block.ok.part holds21_64 0 3211 (by decide +kernel)))

theorem holds20_64 : Block.ok 16 data20_64 :=
  Block.pass (b := (Block.add (Block.part data21_62 3573 438) (Block.part data21_63 0 3373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_62 3573 438 (by decide +kernel)) (Block.ok.part holds21_63 0 3373 (by decide +kernel)))

theorem holds20_63 : Block.ok 16 data20_63 :=
  Block.pass (b := (Block.add (Block.part data21_61 3737 273) (Block.part data21_62 0 3573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_61 3737 273 (by decide +kernel)) (Block.ok.part holds21_62 0 3573 (by decide +kernel)))

theorem holds20_62 : Block.ok 16 data20_62 :=
  Block.pass (b := (Block.add (Block.part data21_60 3819 192) (Block.part data21_61 0 3737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_60 3819 192 (by decide +kernel)) (Block.ok.part holds21_61 0 3737 (by decide +kernel)))

theorem holds20_61 : Block.ok 16 data20_61 :=
  Block.pass (b := (Block.add (Block.part data21_59 3834 176) (Block.part data21_60 0 3819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_59 3834 176 (by decide +kernel)) (Block.ok.part holds21_60 0 3819 (by decide +kernel)))

theorem holds20_60 : Block.ok 16 data20_60 :=
  Block.pass (b := (Block.add (Block.part data21_58 3929 82) (Block.part data21_59 0 3834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_58 3929 82 (by decide +kernel)) (Block.ok.part holds21_59 0 3834 (by decide +kernel)))

theorem holds20_59 : Block.ok 16 data20_59 :=
  Block.pass (b := (Block.add (Block.part data21_57 3984 27) (Block.part data21_58 0 3929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_57 3984 27 (by decide +kernel)) (Block.ok.part holds21_58 0 3929 (by decide +kernel)))

theorem holds20_58 : Block.ok 16 data20_58 :=
  Block.pass (b := (Block.add (Block.part data21_56 3971 39) (Block.part data21_57 0 3984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_56 3971 39 (by decide +kernel)) (Block.ok.part holds21_57 0 3984 (by decide +kernel)))

theorem holds20_57 : Block.ok 16 data20_57 :=
  Block.pass (b := (Block.add (Block.part data21_55 3885 126) (Block.part data21_56 0 3971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_55 3885 126 (by decide +kernel)) (Block.ok.part holds21_56 0 3971 (by decide +kernel)))

theorem holds20_56 : Block.ok 16 data20_56 :=
  Block.pass (b := (Block.add (Block.part data21_54 3790 221) (Block.part data21_55 0 3885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_54 3790 221 (by decide +kernel)) (Block.ok.part holds21_55 0 3885 (by decide +kernel)))

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.add (Block.part data21_53 3690 320) (Block.part data21_54 0 3790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_53 3690 320 (by decide +kernel)) (Block.ok.part holds21_54 0 3790 (by decide +kernel)))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part data21_52 3529 482) (Block.part data21_53 0 3690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_52 3529 482 (by decide +kernel)) (Block.ok.part holds21_53 0 3690 (by decide +kernel)))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part data21_51 3380 631) (Block.part data21_52 0 3529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_51 3380 631 (by decide +kernel)) (Block.ok.part holds21_52 0 3529 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.add (Block.part data21_50 3306 704) (Block.part data21_51 0 3380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_50 3306 704 (by decide +kernel)) (Block.ok.part holds21_51 0 3380 (by decide +kernel)))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_49 3133 878) (Block.part data21_50 0 3306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_49 3133 878 (by decide +kernel)) (Block.ok.part holds21_50 0 3306 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_48 3097 914) (Block.part data21_49 0 3133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_48 3097 914 (by decide +kernel)) (Block.ok.part holds21_49 0 3133 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_47 3142 868) (Block.part data21_48 0 3097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 3142 868 (by decide +kernel)) (Block.ok.part holds21_48 0 3097 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part data21_46 3100 911) (Block.part data21_47 0 3142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 3100 911 (by decide +kernel)) (Block.ok.part holds21_47 0 3142 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_45 3071 939) (Block.part data21_46 0 3100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 3071 939 (by decide +kernel)) (Block.ok.part holds21_46 0 3100 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_44 2916 1095) (Block.part data21_45 0 3071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 2916 1095 (by decide +kernel)) (Block.ok.part holds21_45 0 3071 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_43 2819 1192) (Block.part data21_44 0 2916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 2819 1192 (by decide +kernel)) (Block.ok.part holds21_44 0 2916 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_42 2813 1197) (Block.part data21_43 0 2819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 2813 1197 (by decide +kernel)) (Block.ok.part holds21_43 0 2819 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_41 2795 1216) (Block.part data21_42 0 2813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 2795 1216 (by decide +kernel)) (Block.ok.part holds21_42 0 2813 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_40 2731 1280) (Block.part data21_41 0 2795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 2731 1280 (by decide +kernel)) (Block.ok.part holds21_41 0 2795 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_39 2540 1470) (Block.part data21_40 0 2731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 2540 1470 (by decide +kernel)) (Block.ok.part holds21_40 0 2731 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_38 2464 1547) (Block.part data21_39 0 2540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 2464 1547 (by decide +kernel)) (Block.ok.part holds21_39 0 2540 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_37 2374 1637) (Block.part data21_38 0 2464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 2374 1637 (by decide +kernel)) (Block.ok.part holds21_38 0 2464 (by decide +kernel)))
