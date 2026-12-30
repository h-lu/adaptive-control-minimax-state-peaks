module

public import PeakReview.Proofs.Press12.Part00084

/-! Terminal root 12. The kernel checks every transition on 147,454 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds37_84 : Block.ok 12 data37_84 :=
  Block.pass (b := (Block.add (Block.part data38_79 1445 2648) (Block.part data38_80 0 1035))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_79 1445 2648 (by decide +kernel)) (Block.ok.part holds38_80 0 1035 (by decide +kernel)))

theorem holds37_83 : Block.ok 12 data37_83 :=
  Block.pass (b := (Block.add (Block.part data38_78 1810 2283) (Block.part data38_79 0 1445))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_78 1810 2283 (by decide +kernel)) (Block.ok.part holds38_79 0 1445 (by decide +kernel)))

theorem holds37_82 : Block.ok 12 data37_82 :=
  Block.pass (b := (Block.add (Block.part data38_77 2058 2035) (Block.part data38_78 0 1810))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_77 2058 2035 (by decide +kernel)) (Block.ok.part holds38_78 0 1810 (by decide +kernel)))

theorem holds37_81 : Block.ok 12 data37_81 :=
  Block.pass (b := (Block.add (Block.part data38_76 2407 1686) (Block.part data38_77 0 2058))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_76 2407 1686 (by decide +kernel)) (Block.ok.part holds38_77 0 2058 (by decide +kernel)))

theorem holds37_80 : Block.ok 12 data37_80 :=
  Block.pass (b := (Block.add (Block.part data38_75 2674 1418) (Block.part data38_76 0 2407))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_75 2674 1418 (by decide +kernel)) (Block.ok.part holds38_76 0 2407 (by decide +kernel)))

theorem holds37_79 : Block.ok 12 data37_79 :=
  Block.pass (b := (Block.add (Block.part data38_74 2849 1244) (Block.part data38_75 0 2674))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_74 2849 1244 (by decide +kernel)) (Block.ok.part holds38_75 0 2674 (by decide +kernel)))

theorem holds37_78 : Block.ok 12 data37_78 :=
  Block.pass (b := (Block.add (Block.part data38_73 3170 923) (Block.part data38_74 0 2849))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_73 3170 923 (by decide +kernel)) (Block.ok.part holds38_74 0 2849 (by decide +kernel)))

theorem holds37_77 : Block.ok 12 data37_77 :=
  Block.pass (b := (Block.add (Block.part data38_72 3645 448) (Block.part data38_73 0 3170))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_72 3645 448 (by decide +kernel)) (Block.ok.part holds38_73 0 3170 (by decide +kernel)))

theorem holds37_76 : Block.ok 12 data37_76 :=
  Block.pass (b := (Block.part data38_72 37 3608)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_72 37 3608 (by decide +kernel))

theorem holds37_75 : Block.ok 12 data37_75 :=
  Block.pass (b := (Block.add (Block.part data38_71 536 3557) (Block.part data38_72 0 37))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_71 536 3557 (by decide +kernel)) (Block.ok.part holds38_72 0 37 (by decide +kernel)))

theorem holds37_74 : Block.ok 12 data37_74 :=
  Block.pass (b := (Block.add (Block.part data38_70 1000 3093) (Block.part data38_71 0 536))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_70 1000 3093 (by decide +kernel)) (Block.ok.part holds38_71 0 536 (by decide +kernel)))

theorem holds37_73 : Block.ok 12 data37_73 :=
  Block.pass (b := (Block.add (Block.part data38_69 1497 2596) (Block.part data38_70 0 1000))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_69 1497 2596 (by decide +kernel)) (Block.ok.part holds38_70 0 1000 (by decide +kernel)))

theorem holds37_72 : Block.ok 12 data37_72 :=
  Block.pass (b := (Block.add (Block.part data38_68 2042 2051) (Block.part data38_69 0 1497))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_68 2042 2051 (by decide +kernel)) (Block.ok.part holds38_69 0 1497 (by decide +kernel)))

theorem holds37_71 : Block.ok 12 data37_71 :=
  Block.pass (b := (Block.add (Block.part data38_67 2417 1675) (Block.part data38_68 0 2042))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_67 2417 1675 (by decide +kernel)) (Block.ok.part holds38_68 0 2042 (by decide +kernel)))

theorem holds37_70 : Block.ok 12 data37_70 :=
  Block.pass (b := (Block.add (Block.part data38_66 2753 1340) (Block.part data38_67 0 2417))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_66 2753 1340 (by decide +kernel)) (Block.ok.part holds38_67 0 2417 (by decide +kernel)))

theorem holds37_69 : Block.ok 12 data37_69 :=
  Block.pass (b := (Block.add (Block.part data38_65 3055 1038) (Block.part data38_66 0 2753))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_65 3055 1038 (by decide +kernel)) (Block.ok.part holds38_66 0 2753 (by decide +kernel)))

theorem holds37_68 : Block.ok 12 data37_68 :=
  Block.pass (b := (Block.add (Block.part data38_64 3301 792) (Block.part data38_65 0 3055))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_64 3301 792 (by decide +kernel)) (Block.ok.part holds38_65 0 3055 (by decide +kernel)))

theorem holds37_67 : Block.ok 12 data37_67 :=
  Block.pass (b := (Block.add (Block.part data38_63 3457 636) (Block.part data38_64 0 3301))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_63 3457 636 (by decide +kernel)) (Block.ok.part holds38_64 0 3301 (by decide +kernel)))

theorem holds37_66 : Block.ok 12 data37_66 :=
  Block.pass (b := (Block.add (Block.part data38_62 3629 464) (Block.part data38_63 0 3457))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_62 3629 464 (by decide +kernel)) (Block.ok.part holds38_63 0 3457 (by decide +kernel)))

theorem holds37_65 : Block.ok 12 data37_65 :=
  Block.pass (b := (Block.add (Block.part data38_61 3797 296) (Block.part data38_62 0 3629))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_61 3797 296 (by decide +kernel)) (Block.ok.part holds38_62 0 3629 (by decide +kernel)))

theorem holds37_64 : Block.ok 12 data37_64 :=
  Block.pass (b := (Block.add (Block.part data38_60 4039 54) (Block.part data38_61 0 3797))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_60 4039 54 (by decide +kernel)) (Block.ok.part holds38_61 0 3797 (by decide +kernel)))

theorem holds37_63 : Block.ok 12 data37_63 :=
  Block.pass (b := (Block.part data38_60 123 3916)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_60 123 3916 (by decide +kernel))

theorem holds37_62 : Block.ok 12 data37_62 :=
  Block.pass (b := (Block.add (Block.part data38_59 290 3802) (Block.part data38_60 0 123))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_59 290 3802 (by decide +kernel)) (Block.ok.part holds38_60 0 123 (by decide +kernel)))

theorem holds37_61 : Block.ok 12 data37_61 :=
  Block.pass (b := (Block.add (Block.part data38_58 429 3664) (Block.part data38_59 0 290))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_58 429 3664 (by decide +kernel)) (Block.ok.part holds38_59 0 290 (by decide +kernel)))

theorem holds37_60 : Block.ok 12 data37_60 :=
  Block.pass (b := (Block.add (Block.part data38_57 733 3360) (Block.part data38_58 0 429))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_57 733 3360 (by decide +kernel)) (Block.ok.part holds38_58 0 429 (by decide +kernel)))

theorem holds37_59 : Block.ok 12 data37_59 :=
  Block.pass (b := (Block.add (Block.part data38_56 1138 2955) (Block.part data38_57 0 733))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_56 1138 2955 (by decide +kernel)) (Block.ok.part holds38_57 0 733 (by decide +kernel)))

theorem holds37_58 : Block.ok 12 data37_58 :=
  Block.pass (b := (Block.add (Block.part data38_55 1622 2471) (Block.part data38_56 0 1138))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_55 1622 2471 (by decide +kernel)) (Block.ok.part holds38_56 0 1138 (by decide +kernel)))

theorem holds37_57 : Block.ok 12 data37_57 :=
  Block.pass (b := (Block.add (Block.part data38_54 1970 2123) (Block.part data38_55 0 1622))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_54 1970 2123 (by decide +kernel)) (Block.ok.part holds38_55 0 1622 (by decide +kernel)))

theorem holds37_56 : Block.ok 12 data37_56 :=
  Block.pass (b := (Block.add (Block.part data38_53 2299 1794) (Block.part data38_54 0 1970))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_53 2299 1794 (by decide +kernel)) (Block.ok.part holds38_54 0 1970 (by decide +kernel)))

theorem holds37_55 : Block.ok 12 data37_55 :=
  Block.pass (b := (Block.add (Block.part data38_52 2526 1567) (Block.part data38_53 0 2299))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_52 2526 1567 (by decide +kernel)) (Block.ok.part holds38_53 0 2299 (by decide +kernel)))

theorem holds37_54 : Block.ok 12 data37_54 :=
  Block.pass (b := (Block.add (Block.part data38_51 2835 1258) (Block.part data38_52 0 2526))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_51 2835 1258 (by decide +kernel)) (Block.ok.part holds38_52 0 2526 (by decide +kernel)))

theorem holds37_53 : Block.ok 12 data37_53 :=
  Block.pass (b := (Block.add (Block.part data38_50 3058 1034) (Block.part data38_51 0 2835))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_50 3058 1034 (by decide +kernel)) (Block.ok.part holds38_51 0 2835 (by decide +kernel)))

theorem holds37_52 : Block.ok 12 data37_52 :=
  Block.pass (b := (Block.add (Block.part data38_49 3229 864) (Block.part data38_50 0 3058))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_49 3229 864 (by decide +kernel)) (Block.ok.part holds38_50 0 3058 (by decide +kernel)))

theorem holds37_51 : Block.ok 12 data37_51 :=
  Block.pass (b := (Block.add (Block.part data38_48 3563 530) (Block.part data38_49 0 3229))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_48 3563 530 (by decide +kernel)) (Block.ok.part holds38_49 0 3229 (by decide +kernel)))

theorem holds37_50 : Block.ok 12 data37_50 :=
  Block.pass (b := (Block.add (Block.part data38_47 3884 209) (Block.part data38_48 0 3563))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_47 3884 209 (by decide +kernel)) (Block.ok.part holds38_48 0 3563 (by decide +kernel)))

theorem holds37_49 : Block.ok 12 data37_49 :=
  Block.pass (b := (Block.part data38_47 223 3661)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_47 223 3661 (by decide +kernel))
