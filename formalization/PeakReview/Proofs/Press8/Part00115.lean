module

public import PeakReview.Proofs.Press8.Part00109

/-! Terminal root 8. The kernel checks every transition on 146,614 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds38_86 : Block.ok 8 data38_86 :=
  Block.pass (b := (Block.add (Block.part data39_73 3302 793) (Block.part data39_74 0 3117))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_73 3302 793 (by decide +kernel)) (Block.ok.part holds39_74 0 3117 (by decide +kernel)))

theorem holds38_85 : Block.ok 8 data38_85 :=
  Block.pass (b := (Block.add (Block.part data39_72 3690 405) (Block.part data39_73 0 3302))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_72 3690 405 (by decide +kernel)) (Block.ok.part holds39_73 0 3302 (by decide +kernel)))

theorem holds38_84 : Block.ok 8 data38_84 :=
  Block.pass (b := (Block.add (Block.part data39_71 3978 117) (Block.part data39_72 0 3690))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_71 3978 117 (by decide +kernel)) (Block.ok.part holds39_72 0 3690 (by decide +kernel)))

theorem holds38_83 : Block.ok 8 data38_83 :=
  Block.pass (b := (Block.part data39_71 225 3753)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_71 225 3753 (by decide +kernel))

theorem holds38_82 : Block.ok 8 data38_82 :=
  Block.pass (b := (Block.add (Block.part data39_70 496 3598) (Block.part data39_71 0 225))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_70 496 3598 (by decide +kernel)) (Block.ok.part holds39_71 0 225 (by decide +kernel)))

theorem holds38_81 : Block.ok 8 data38_81 :=
  Block.pass (b := (Block.add (Block.part data39_69 672 3423) (Block.part data39_70 0 496))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_69 672 3423 (by decide +kernel)) (Block.ok.part holds39_70 0 496 (by decide +kernel)))

theorem holds38_80 : Block.ok 8 data38_80 :=
  Block.pass (b := (Block.add (Block.part data39_68 1101 2994) (Block.part data39_69 0 672))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_68 1101 2994 (by decide +kernel)) (Block.ok.part holds39_69 0 672 (by decide +kernel)))

theorem holds38_79 : Block.ok 8 data38_79 :=
  Block.pass (b := (Block.add (Block.part data39_67 1456 2639) (Block.part data39_68 0 1101))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_67 1456 2639 (by decide +kernel)) (Block.ok.part holds39_68 0 1101 (by decide +kernel)))

theorem holds38_78 : Block.ok 8 data38_78 :=
  Block.pass (b := (Block.add (Block.part data39_66 1754 2340) (Block.part data39_67 0 1456))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_66 1754 2340 (by decide +kernel)) (Block.ok.part holds39_67 0 1456 (by decide +kernel)))

theorem holds38_77 : Block.ok 8 data38_77 :=
  Block.pass (b := (Block.add (Block.part data39_65 1820 2275) (Block.part data39_66 0 1754))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_65 1820 2275 (by decide +kernel)) (Block.ok.part holds39_66 0 1754 (by decide +kernel)))

theorem holds38_76 : Block.ok 8 data38_76 :=
  Block.pass (b := (Block.add (Block.part data39_64 2062 2033) (Block.part data39_65 0 1820))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_64 2062 2033 (by decide +kernel)) (Block.ok.part holds39_65 0 1820 (by decide +kernel)))

theorem holds38_75 : Block.ok 8 data38_75 :=
  Block.pass (b := (Block.add (Block.part data39_63 2163 1932) (Block.part data39_64 0 2062))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_63 2163 1932 (by decide +kernel)) (Block.ok.part holds39_64 0 2062 (by decide +kernel)))

theorem holds38_74 : Block.ok 8 data38_74 :=
  Block.pass (b := (Block.add (Block.part data39_62 2334 1760) (Block.part data39_63 0 2163))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_62 2334 1760 (by decide +kernel)) (Block.ok.part holds39_63 0 2163 (by decide +kernel)))

theorem holds38_73 : Block.ok 8 data38_73 :=
  Block.pass (b := (Block.add (Block.part data39_61 2330 1765) (Block.part data39_62 0 2334))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_61 2330 1765 (by decide +kernel)) (Block.ok.part holds39_62 0 2334 (by decide +kernel)))

theorem holds38_72 : Block.ok 8 data38_72 :=
  Block.pass (b := (Block.add (Block.part data39_60 2418 1677) (Block.part data39_61 0 2330))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_60 2418 1677 (by decide +kernel)) (Block.ok.part holds39_61 0 2330 (by decide +kernel)))

theorem holds38_71 : Block.ok 8 data38_71 :=
  Block.pass (b := (Block.add (Block.part data39_59 2711 1384) (Block.part data39_60 0 2418))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_59 2711 1384 (by decide +kernel)) (Block.ok.part holds39_60 0 2418 (by decide +kernel)))

theorem holds38_70 : Block.ok 8 data38_70 :=
  Block.pass (b := (Block.add (Block.part data39_58 3073 1021) (Block.part data39_59 0 2711))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_58 3073 1021 (by decide +kernel)) (Block.ok.part holds39_59 0 2711 (by decide +kernel)))

theorem holds38_69 : Block.ok 8 data38_69 :=
  Block.pass (b := (Block.add (Block.part data39_57 3584 511) (Block.part data39_58 0 3073))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_57 3584 511 (by decide +kernel)) (Block.ok.part holds39_58 0 3073 (by decide +kernel)))

theorem holds38_68 : Block.ok 8 data38_68 :=
  Block.pass (b := (Block.part data39_57 217 3367)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_57 217 3367 (by decide +kernel))

theorem holds38_67 : Block.ok 8 data38_67 :=
  Block.pass (b := (Block.add (Block.part data39_56 1164 2931) (Block.part data39_57 0 217))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_56 1164 2931 (by decide +kernel)) (Block.ok.part holds39_57 0 217 (by decide +kernel)))

theorem holds38_66 : Block.ok 8 data38_66 :=
  Block.pass (b := (Block.add (Block.part data39_55 1981 2114) (Block.part data39_56 0 1164))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_55 1981 2114 (by decide +kernel)) (Block.ok.part holds39_56 0 1164 (by decide +kernel)))

theorem holds38_65 : Block.ok 8 data38_65 :=
  Block.pass (b := (Block.add (Block.part data39_54 2737 1357) (Block.part data39_55 0 1981))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_54 2737 1357 (by decide +kernel)) (Block.ok.part holds39_55 0 1981 (by decide +kernel)))

theorem holds38_64 : Block.ok 8 data38_64 :=
  Block.pass (b := (Block.add (Block.part data39_53 3667 428) (Block.part data39_54 0 2737))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_53 3667 428 (by decide +kernel)) (Block.ok.part holds39_54 0 2737 (by decide +kernel)))

theorem holds38_63 : Block.ok 8 data38_63 :=
  Block.pass (b := (Block.part data39_53 353 3314)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_53 353 3314 (by decide +kernel))

theorem holds38_62 : Block.ok 8 data38_62 :=
  Block.pass (b := (Block.add (Block.part data39_52 1107 2988) (Block.part data39_53 0 353))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_52 1107 2988 (by decide +kernel)) (Block.ok.part holds39_53 0 353 (by decide +kernel)))

theorem holds38_61 : Block.ok 8 data38_61 :=
  Block.pass (b := (Block.add (Block.part data39_51 1942 2153) (Block.part data39_52 0 1107))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_51 1942 2153 (by decide +kernel)) (Block.ok.part holds39_52 0 1107 (by decide +kernel)))

theorem holds38_60 : Block.ok 8 data38_60 :=
  Block.pass (b := (Block.add (Block.part data39_50 2709 1385) (Block.part data39_51 0 1942))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_50 2709 1385 (by decide +kernel)) (Block.ok.part holds39_51 0 1942 (by decide +kernel)))

theorem holds38_59 : Block.ok 8 data38_59 :=
  Block.pass (b := (Block.add (Block.part data39_49 3277 818) (Block.part data39_50 0 2709))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_49 3277 818 (by decide +kernel)) (Block.ok.part holds39_50 0 2709 (by decide +kernel)))

theorem holds38_58 : Block.ok 8 data38_58 :=
  Block.pass (b := (Block.add (Block.part data39_48 3733 362) (Block.part data39_49 0 3277))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_48 3733 362 (by decide +kernel)) (Block.ok.part holds39_49 0 3277 (by decide +kernel)))

theorem holds38_57 : Block.ok 8 data38_57 :=
  Block.pass (b := (Block.part data39_48 215 3518)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_48 215 3518 (by decide +kernel))

theorem holds38_56 : Block.ok 8 data38_56 :=
  Block.pass (b := (Block.add (Block.part data39_47 771 3323) (Block.part data39_48 0 215))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_47 771 3323 (by decide +kernel)) (Block.ok.part holds39_48 0 215 (by decide +kernel)))

theorem holds38_55 : Block.ok 8 data38_55 :=
  Block.pass (b := (Block.add (Block.part data39_46 1377 2718) (Block.part data39_47 0 771))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_46 1377 2718 (by decide +kernel)) (Block.ok.part holds39_47 0 771 (by decide +kernel)))

theorem holds38_54 : Block.ok 8 data38_54 :=
  Block.pass (b := (Block.add (Block.part data39_45 1872 2223) (Block.part data39_46 0 1377))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_45 1872 2223 (by decide +kernel)) (Block.ok.part holds39_46 0 1377 (by decide +kernel)))

theorem holds38_53 : Block.ok 8 data38_53 :=
  Block.pass (b := (Block.add (Block.part data39_44 2439 1656) (Block.part data39_45 0 1872))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_44 2439 1656 (by decide +kernel)) (Block.ok.part holds39_45 0 1872 (by decide +kernel)))

theorem holds38_52 : Block.ok 8 data38_52 :=
  Block.pass (b := (Block.add (Block.part data39_43 2973 1121) (Block.part data39_44 0 2439))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_43 2973 1121 (by decide +kernel)) (Block.ok.part holds39_44 0 2439 (by decide +kernel)))

theorem holds38_51 : Block.ok 8 data38_51 :=
  Block.pass (b := (Block.add (Block.part data39_42 3508 587) (Block.part data39_43 0 2973))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_42 3508 587 (by decide +kernel)) (Block.ok.part holds39_43 0 2973 (by decide +kernel)))
