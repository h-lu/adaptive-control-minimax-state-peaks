module

public import PeakReview.Proofs.Edge16S020.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,555 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_69 : Block.ok 16 data21_69 :=
  Block.pass (b := (Block.add (Block.part data22_64 2534 1473) (Block.part data22_65 0 2187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_64 2534 1473 (by decide +kernel)) (Block.ok.part holds22_65 0 2187 (by decide +kernel)))

theorem holds21_68 : Block.ok 16 data21_68 :=
  Block.pass (b := (Block.add (Block.part data22_63 2818 1188) (Block.part data22_64 0 2534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_63 2818 1188 (by decide +kernel)) (Block.ok.part holds22_64 0 2534 (by decide +kernel)))

theorem holds21_67 : Block.ok 16 data21_67 :=
  Block.pass (b := (Block.add (Block.part data22_62 3126 880) (Block.part data22_63 0 2818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_62 3126 880 (by decide +kernel)) (Block.ok.part holds22_63 0 2818 (by decide +kernel)))

theorem holds21_66 : Block.ok 16 data21_66 :=
  Block.pass (b := (Block.add (Block.part data22_61 3463 543) (Block.part data22_62 0 3126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_61 3463 543 (by decide +kernel)) (Block.ok.part holds22_62 0 3126 (by decide +kernel)))

theorem holds21_65 : Block.ok 16 data21_65 :=
  Block.pass (b := (Block.add (Block.part data22_60 3838 168) (Block.part data22_61 0 3463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_60 3838 168 (by decide +kernel)) (Block.ok.part holds22_61 0 3463 (by decide +kernel)))

theorem holds21_64 : Block.ok 16 data21_64 :=
  Block.pass (b := (Block.part data22_60 135 3703)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_60 135 3703 (by decide +kernel))

theorem holds21_63 : Block.ok 16 data21_63 :=
  Block.pass (b := (Block.add (Block.part data22_59 296 3711) (Block.part data22_60 0 135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_59 296 3711 (by decide +kernel)) (Block.ok.part holds22_60 0 135 (by decide +kernel)))

theorem holds21_62 : Block.ok 16 data21_62 :=
  Block.pass (b := (Block.add (Block.part data22_58 306 3700) (Block.part data22_59 0 296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_58 306 3700 (by decide +kernel)) (Block.ok.part holds22_59 0 296 (by decide +kernel)))

theorem holds21_61 : Block.ok 16 data21_61 :=
  Block.pass (b := (Block.add (Block.part data22_57 210 3796) (Block.part data22_58 0 306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_57 210 3796 (by decide +kernel)) (Block.ok.part holds22_58 0 306 (by decide +kernel)))

theorem holds21_60 : Block.ok 16 data21_60 :=
  Block.pass (b := (Block.add (Block.part data22_56 251 3755) (Block.part data22_57 0 210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_56 251 3755 (by decide +kernel)) (Block.ok.part holds22_57 0 210 (by decide +kernel)))

theorem holds21_59 : Block.ok 16 data21_59 :=
  Block.pass (b := (Block.add (Block.part data22_55 400 3606) (Block.part data22_56 0 251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_55 400 3606 (by decide +kernel)) (Block.ok.part holds22_56 0 251 (by decide +kernel)))

theorem holds21_58 : Block.ok 16 data21_58 :=
  Block.pass (b := (Block.add (Block.part data22_54 518 3489) (Block.part data22_55 0 400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_54 518 3489 (by decide +kernel)) (Block.ok.part holds22_55 0 400 (by decide +kernel)))

theorem holds21_57 : Block.ok 16 data21_57 :=
  Block.pass (b := (Block.add (Block.part data22_53 563 3443) (Block.part data22_54 0 518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_53 563 3443 (by decide +kernel)) (Block.ok.part holds22_54 0 518 (by decide +kernel)))

theorem holds21_56 : Block.ok 16 data21_56 :=
  Block.pass (b := (Block.add (Block.part data22_52 742 3264) (Block.part data22_53 0 563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_52 742 3264 (by decide +kernel)) (Block.ok.part holds22_53 0 563 (by decide +kernel)))

theorem holds21_55 : Block.ok 16 data21_55 :=
  Block.pass (b := (Block.add (Block.part data22_51 1077 2929) (Block.part data22_52 0 742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_51 1077 2929 (by decide +kernel)) (Block.ok.part holds22_52 0 742 (by decide +kernel)))

theorem holds21_54 : Block.ok 16 data21_54 :=
  Block.pass (b := (Block.add (Block.part data22_50 1398 2608) (Block.part data22_51 0 1077))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_50 1398 2608 (by decide +kernel)) (Block.ok.part holds22_51 0 1077 (by decide +kernel)))

theorem holds21_53 : Block.ok 16 data21_53 :=
  Block.pass (b := (Block.add (Block.part data22_49 1721 2286) (Block.part data22_50 0 1398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_49 1721 2286 (by decide +kernel)) (Block.ok.part holds22_50 0 1398 (by decide +kernel)))

theorem holds21_52 : Block.ok 16 data21_52 :=
  Block.pass (b := (Block.add (Block.part data22_48 2068 1938) (Block.part data22_49 0 1721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_48 2068 1938 (by decide +kernel)) (Block.ok.part holds22_49 0 1721 (by decide +kernel)))

theorem holds21_51 : Block.ok 16 data21_51 :=
  Block.pass (b := (Block.add (Block.part data22_47 2367 1639) (Block.part data22_48 0 2068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_47 2367 1639 (by decide +kernel)) (Block.ok.part holds22_48 0 2068 (by decide +kernel)))

theorem holds21_50 : Block.ok 16 data21_50 :=
  Block.pass (b := (Block.add (Block.part data22_46 2541 1465) (Block.part data22_47 0 2367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_46 2541 1465 (by decide +kernel)) (Block.ok.part holds22_47 0 2367 (by decide +kernel)))

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.add (Block.part data22_45 2698 1308) (Block.part data22_46 0 2541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_45 2698 1308 (by decide +kernel)) (Block.ok.part holds22_46 0 2541 (by decide +kernel)))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.add (Block.part data22_44 2785 1222) (Block.part data22_45 0 2698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_44 2785 1222 (by decide +kernel)) (Block.ok.part holds22_45 0 2698 (by decide +kernel)))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part data22_43 2847 1159) (Block.part data22_44 0 2785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_43 2847 1159 (by decide +kernel)) (Block.ok.part holds22_44 0 2785 (by decide +kernel)))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_42 2896 1110) (Block.part data22_43 0 2847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_42 2896 1110 (by decide +kernel)) (Block.ok.part holds22_43 0 2847 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part data22_41 2916 1090) (Block.part data22_42 0 2896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_41 2916 1090 (by decide +kernel)) (Block.ok.part holds22_42 0 2896 (by decide +kernel)))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part data22_40 2877 1129) (Block.part data22_41 0 2916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_40 2877 1129 (by decide +kernel)) (Block.ok.part holds22_41 0 2916 (by decide +kernel)))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part data22_39 2842 1165) (Block.part data22_40 0 2877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_39 2842 1165 (by decide +kernel)) (Block.ok.part holds22_40 0 2877 (by decide +kernel)))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_38 2898 1108) (Block.part data22_39 0 2842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 2898 1108 (by decide +kernel)) (Block.ok.part holds22_39 0 2842 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_37 2931 1075) (Block.part data22_38 0 2898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 2931 1075 (by decide +kernel)) (Block.ok.part holds22_38 0 2898 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_36 2992 1014) (Block.part data22_37 0 2931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 2992 1014 (by decide +kernel)) (Block.ok.part holds22_37 0 2931 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_35 3112 894) (Block.part data22_36 0 2992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 3112 894 (by decide +kernel)) (Block.ok.part holds22_36 0 2992 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_34 3230 777) (Block.part data22_35 0 3112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 3230 777 (by decide +kernel)) (Block.ok.part holds22_35 0 3112 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_33 3256 750) (Block.part data22_34 0 3230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 3256 750 (by decide +kernel)) (Block.ok.part holds22_34 0 3230 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_32 3377 629) (Block.part data22_33 0 3256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 3377 629 (by decide +kernel)) (Block.ok.part holds22_33 0 3256 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_31 3600 406) (Block.part data22_32 0 3377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 3600 406 (by decide +kernel)) (Block.ok.part holds22_32 0 3377 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_30 3838 168) (Block.part data22_31 0 3600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 3838 168 (by decide +kernel)) (Block.ok.part holds22_31 0 3600 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.part data22_30 43 3795)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_30 43 3795 (by decide +kernel))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_29 444 3563) (Block.part data22_30 0 43))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 444 3563 (by decide +kernel)) (Block.ok.part holds22_30 0 43 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_28 929 3077) (Block.part data22_29 0 444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 929 3077 (by decide +kernel)) (Block.ok.part holds22_29 0 444 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_27 1275 2731) (Block.part data22_28 0 929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 1275 2731 (by decide +kernel)) (Block.ok.part holds22_28 0 929 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_26 1535 2471) (Block.part data22_27 0 1275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 1535 2471 (by decide +kernel)) (Block.ok.part holds22_27 0 1275 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_25 1904 2102) (Block.part data22_26 0 1535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 1904 2102 (by decide +kernel)) (Block.ok.part holds22_26 0 1535 (by decide +kernel)))
