module

public import PeakReview.Proofs.Press8.Part00211

/-! Terminal root 8. The kernel checks every transition on 146,808 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds33_66 : Block.ok 8 data33_66 :=
  Block.pass (b := (Block.add (Block.part data34_77 654 3409) (Block.part data34_78 0 1364))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_77 654 3409 (by decide +kernel)) (Block.ok.part holds34_78 0 1364 (by decide +kernel)))

theorem holds33_65 : Block.ok 8 data33_65 :=
  Block.pass (b := (Block.add (Block.part data34_75 4038 25) (Block.add data34_76 (Block.part data34_77 0 654)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_75 4038 25 (by decide +kernel)) (Block.ok.add holds34_76 (Block.ok.part holds34_77 0 654 (by decide +kernel))))

theorem holds33_64 : Block.ok 8 data33_64 :=
  Block.pass (b := (Block.add (Block.part data34_74 3144 919) (Block.part data34_75 0 4038))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_74 3144 919 (by decide +kernel)) (Block.ok.part holds34_75 0 4038 (by decide +kernel)))

theorem holds33_63 : Block.ok 8 data33_63 :=
  Block.pass (b := (Block.add (Block.part data34_73 2361 1702) (Block.part data34_74 0 3144))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_73 2361 1702 (by decide +kernel)) (Block.ok.part holds34_74 0 3144 (by decide +kernel)))

theorem holds33_62 : Block.ok 8 data33_62 :=
  Block.pass (b := (Block.add (Block.part data34_72 1458 2605) (Block.part data34_73 0 2361))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_72 1458 2605 (by decide +kernel)) (Block.ok.part holds34_73 0 2361 (by decide +kernel)))

theorem holds33_61 : Block.ok 8 data33_61 :=
  Block.pass (b := (Block.add (Block.part data34_71 698 3365) (Block.part data34_72 0 1458))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_71 698 3365 (by decide +kernel)) (Block.ok.part holds34_72 0 1458 (by decide +kernel)))

theorem holds33_60 : Block.ok 8 data33_60 :=
  Block.pass (b := (Block.add (Block.part data34_70 3 4060) (Block.part data34_71 0 698))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_70 3 4060 (by decide +kernel)) (Block.ok.part holds34_71 0 698 (by decide +kernel)))

theorem holds33_59 : Block.ok 8 data33_59 :=
  Block.pass (b := (Block.add (Block.part data34_68 3273 790) (Block.add data34_69 (Block.part data34_70 0 3)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_68 3273 790 (by decide +kernel)) (Block.ok.add holds34_69 (Block.ok.part holds34_70 0 3 (by decide +kernel))))

theorem holds33_58 : Block.ok 8 data33_58 :=
  Block.pass (b := (Block.add (Block.part data34_67 2412 1651) (Block.part data34_68 0 3273))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_67 2412 1651 (by decide +kernel)) (Block.ok.part holds34_68 0 3273 (by decide +kernel)))

theorem holds33_57 : Block.ok 8 data33_57 :=
  Block.pass (b := (Block.add (Block.part data34_66 1545 2517) (Block.part data34_67 0 2412))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_66 1545 2517 (by decide +kernel)) (Block.ok.part holds34_67 0 2412 (by decide +kernel)))

theorem holds33_56 : Block.ok 8 data33_56 :=
  Block.pass (b := (Block.add (Block.part data34_65 938 3125) (Block.part data34_66 0 1545))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_65 938 3125 (by decide +kernel)) (Block.ok.part holds34_66 0 1545 (by decide +kernel)))

theorem holds33_55 : Block.ok 8 data33_55 :=
  Block.pass (b := (Block.add (Block.part data34_64 178 3885) (Block.part data34_65 0 938))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_64 178 3885 (by decide +kernel)) (Block.ok.part holds34_65 0 938 (by decide +kernel)))

theorem holds33_54 : Block.ok 8 data33_54 :=
  Block.pass (b := (Block.add (Block.part data34_62 3519 544) (Block.add data34_63 (Block.part data34_64 0 178)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_62 3519 544 (by decide +kernel)) (Block.ok.add holds34_63 (Block.ok.part holds34_64 0 178 (by decide +kernel))))

theorem holds33_53 : Block.ok 8 data33_53 :=
  Block.pass (b := (Block.add (Block.part data34_61 2881 1182) (Block.part data34_62 0 3519))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_61 2881 1182 (by decide +kernel)) (Block.ok.part holds34_62 0 3519 (by decide +kernel)))

theorem holds33_52 : Block.ok 8 data33_52 :=
  Block.pass (b := (Block.add (Block.part data34_60 2216 1847) (Block.part data34_61 0 2881))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_60 2216 1847 (by decide +kernel)) (Block.ok.part holds34_61 0 2881 (by decide +kernel)))

theorem holds33_51 : Block.ok 8 data33_51 :=
  Block.pass (b := (Block.add (Block.part data34_59 1558 2505) (Block.part data34_60 0 2216))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_59 1558 2505 (by decide +kernel)) (Block.ok.part holds34_60 0 2216 (by decide +kernel)))

theorem holds33_50 : Block.ok 8 data33_50 :=
  Block.pass (b := (Block.add (Block.part data34_58 935 3128) (Block.part data34_59 0 1558))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_58 935 3128 (by decide +kernel)) (Block.ok.part holds34_59 0 1558 (by decide +kernel)))

theorem holds33_49 : Block.ok 8 data33_49 :=
  Block.pass (b := (Block.add (Block.part data34_57 223 3840) (Block.part data34_58 0 935))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_57 223 3840 (by decide +kernel)) (Block.ok.part holds34_58 0 935 (by decide +kernel)))

theorem holds33_48 : Block.ok 8 data33_48 :=
  Block.pass (b := (Block.add (Block.part data34_55 3640 423) (Block.add data34_56 (Block.part data34_57 0 223)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_55 3640 423 (by decide +kernel)) (Block.ok.add holds34_56 (Block.ok.part holds34_57 0 223 (by decide +kernel))))

theorem holds33_47 : Block.ok 8 data33_47 :=
  Block.pass (b := (Block.add (Block.part data34_54 3019 1044) (Block.part data34_55 0 3640))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_54 3019 1044 (by decide +kernel)) (Block.ok.part holds34_55 0 3640 (by decide +kernel)))

theorem holds33_46 : Block.ok 8 data33_46 :=
  Block.pass (b := (Block.add (Block.part data34_53 2242 1821) (Block.part data34_54 0 3019))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_53 2242 1821 (by decide +kernel)) (Block.ok.part holds34_54 0 3019 (by decide +kernel)))

theorem holds33_45 : Block.ok 8 data33_45 :=
  Block.pass (b := (Block.add (Block.part data34_52 1660 2403) (Block.part data34_53 0 2242))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_52 1660 2403 (by decide +kernel)) (Block.ok.part holds34_53 0 2242 (by decide +kernel)))

theorem holds33_44 : Block.ok 8 data33_44 :=
  Block.pass (b := (Block.add (Block.part data34_51 1077 2986) (Block.part data34_52 0 1660))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_51 1077 2986 (by decide +kernel)) (Block.ok.part holds34_52 0 1660 (by decide +kernel)))

theorem holds33_43 : Block.ok 8 data33_43 :=
  Block.pass (b := (Block.add (Block.part data34_50 542 3521) (Block.part data34_51 0 1077))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_50 542 3521 (by decide +kernel)) (Block.ok.part holds34_51 0 1077 (by decide +kernel)))

theorem holds33_42 : Block.ok 8 data33_42 :=
  Block.pass (b := (Block.add (Block.part data34_48 3918 145) (Block.add data34_49 (Block.part data34_50 0 542)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_48 3918 145 (by decide +kernel)) (Block.ok.add holds34_49 (Block.ok.part holds34_50 0 542 (by decide +kernel))))

theorem holds33_41 : Block.ok 8 data33_41 :=
  Block.pass (b := (Block.add (Block.part data34_47 3304 759) (Block.part data34_48 0 3918))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_47 3304 759 (by decide +kernel)) (Block.ok.part holds34_48 0 3918 (by decide +kernel)))

theorem holds33_40 : Block.ok 8 data33_40 :=
  Block.pass (b := (Block.add (Block.part data34_46 2804 1259) (Block.part data34_47 0 3304))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_46 2804 1259 (by decide +kernel)) (Block.ok.part holds34_47 0 3304 (by decide +kernel)))

theorem holds33_39 : Block.ok 8 data33_39 :=
  Block.pass (b := (Block.add (Block.part data34_45 2314 1749) (Block.part data34_46 0 2804))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_45 2314 1749 (by decide +kernel)) (Block.ok.part holds34_46 0 2804 (by decide +kernel)))

theorem holds33_38 : Block.ok 8 data33_38 :=
  Block.pass (b := (Block.add (Block.part data34_44 1929 2134) (Block.part data34_45 0 2314))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_44 1929 2134 (by decide +kernel)) (Block.ok.part holds34_45 0 2314 (by decide +kernel)))

theorem holds33_37 : Block.ok 8 data33_37 :=
  Block.pass (b := (Block.add (Block.part data34_43 1512 2551) (Block.part data34_44 0 1929))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_43 1512 2551 (by decide +kernel)) (Block.ok.part holds34_44 0 1929 (by decide +kernel)))

theorem holds33_36 : Block.ok 8 data33_36 :=
  Block.pass (b := (Block.add (Block.part data34_42 1158 2905) (Block.part data34_43 0 1512))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_42 1158 2905 (by decide +kernel)) (Block.ok.part holds34_43 0 1512 (by decide +kernel)))

theorem holds33_35 : Block.ok 8 data33_35 :=
  Block.pass (b := (Block.add (Block.part data34_41 831 3232) (Block.part data34_42 0 1158))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_41 831 3232 (by decide +kernel)) (Block.ok.part holds34_42 0 1158 (by decide +kernel)))

theorem holds33_34 : Block.ok 8 data33_34 :=
  Block.pass (b := (Block.add (Block.part data34_40 213 3850) (Block.part data34_41 0 831))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_40 213 3850 (by decide +kernel)) (Block.ok.part holds34_41 0 831 (by decide +kernel)))

theorem holds33_33 : Block.ok 8 data33_33 :=
  Block.pass (b := (Block.add (Block.part data34_38 3708 355) (Block.add data34_39 (Block.part data34_40 0 213)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_38 3708 355 (by decide +kernel)) (Block.ok.add holds34_39 (Block.ok.part holds34_40 0 213 (by decide +kernel))))

theorem holds33_32 : Block.ok 8 data33_32 :=
  Block.pass (b := (Block.add (Block.part data34_37 3054 1009) (Block.part data34_38 0 3708))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_37 3054 1009 (by decide +kernel)) (Block.ok.part holds34_38 0 3708 (by decide +kernel)))

theorem holds33_31 : Block.ok 8 data33_31 :=
  Block.pass (b := (Block.add (Block.part data34_36 2476 1587) (Block.part data34_37 0 3054))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_36 2476 1587 (by decide +kernel)) (Block.ok.part holds34_37 0 3054 (by decide +kernel)))
