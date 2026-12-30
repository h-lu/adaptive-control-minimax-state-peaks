module

public import PeakReview.Proofs.Press12.Part00036

/-! Terminal root 12. The kernel checks every transition on 147,083 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds39_91 : Block.ok 12 data39_91 :=
  Block.pass (b := (Block.add (Block.part data40_66 3831 222) (Block.part data40_67 0 2899))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_66 3831 222 (by decide +kernel)) (Block.ok.part holds40_67 0 2899 (by decide +kernel)))

theorem holds39_90 : Block.ok 12 data39_90 :=
  Block.pass (b := (Block.part data40_66 820 3011)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_66 820 3011 (by decide +kernel))

theorem holds39_89 : Block.ok 12 data39_89 :=
  Block.pass (b := (Block.add (Block.part data40_65 1816 2236) (Block.part data40_66 0 820))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_65 1816 2236 (by decide +kernel)) (Block.ok.part holds40_66 0 820 (by decide +kernel)))

theorem holds39_88 : Block.ok 12 data39_88 :=
  Block.pass (b := (Block.add (Block.part data40_64 2942 1111) (Block.part data40_65 0 1816))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_64 2942 1111 (by decide +kernel)) (Block.ok.part holds40_65 0 1816 (by decide +kernel)))

theorem holds39_87 : Block.ok 12 data39_87 :=
  Block.pass (b := (Block.add (Block.part data40_63 3969 83) (Block.part data40_64 0 2942))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_63 3969 83 (by decide +kernel)) (Block.ok.part holds40_64 0 2942 (by decide +kernel)))

theorem holds39_86 : Block.ok 12 data39_86 :=
  Block.pass (b := (Block.part data40_63 1009 2960)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_63 1009 2960 (by decide +kernel))

theorem holds39_85 : Block.ok 12 data39_85 :=
  Block.pass (b := (Block.add (Block.part data40_62 2230 1822) (Block.part data40_63 0 1009))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_62 2230 1822 (by decide +kernel)) (Block.ok.part holds40_63 0 1009 (by decide +kernel)))

theorem holds39_84 : Block.ok 12 data39_84 :=
  Block.pass (b := (Block.add (Block.part data40_61 3415 638) (Block.part data40_62 0 2230))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_61 3415 638 (by decide +kernel)) (Block.ok.part holds40_62 0 2230 (by decide +kernel)))

theorem holds39_83 : Block.ok 12 data39_83 :=
  Block.pass (b := (Block.part data40_61 539 2876)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_61 539 2876 (by decide +kernel))

theorem holds39_82 : Block.ok 12 data39_82 :=
  Block.pass (b := (Block.add (Block.part data40_60 1638 2414) (Block.part data40_61 0 539))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_60 1638 2414 (by decide +kernel)) (Block.ok.part holds40_61 0 539 (by decide +kernel)))

theorem holds39_81 : Block.ok 12 data39_81 :=
  Block.pass (b := (Block.add (Block.part data40_59 2426 1627) (Block.part data40_60 0 1638))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_59 2426 1627 (by decide +kernel)) (Block.ok.part holds40_60 0 1638 (by decide +kernel)))

theorem holds39_80 : Block.ok 12 data39_80 :=
  Block.pass (b := (Block.add (Block.part data40_58 3157 895) (Block.part data40_59 0 2426))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_58 3157 895 (by decide +kernel)) (Block.ok.part holds40_59 0 2426 (by decide +kernel)))

theorem holds39_79 : Block.ok 12 data39_79 :=
  Block.pass (b := (Block.part data40_58 18 3139)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_58 18 3139 (by decide +kernel))

theorem holds39_78 : Block.ok 12 data39_78 :=
  Block.pass (b := (Block.add (Block.part data40_57 1099 2954) (Block.part data40_58 0 18))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_57 1099 2954 (by decide +kernel)) (Block.ok.part holds40_58 0 18 (by decide +kernel)))

theorem holds39_77 : Block.ok 12 data39_77 :=
  Block.pass (b := (Block.add (Block.part data40_56 2192 1860) (Block.part data40_57 0 1099))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_56 2192 1860 (by decide +kernel)) (Block.ok.part holds40_57 0 1099 (by decide +kernel)))

theorem holds39_76 : Block.ok 12 data39_76 :=
  Block.pass (b := (Block.add (Block.part data40_55 3070 983) (Block.part data40_56 0 2192))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_55 3070 983 (by decide +kernel)) (Block.ok.part holds40_56 0 2192 (by decide +kernel)))

theorem holds39_75 : Block.ok 12 data39_75 :=
  Block.pass (b := (Block.add (Block.part data40_54 4029 23) (Block.part data40_55 0 3070))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_54 4029 23 (by decide +kernel)) (Block.ok.part holds40_55 0 3070 (by decide +kernel)))

theorem holds39_74 : Block.ok 12 data39_74 :=
  Block.pass (b := (Block.part data40_54 905 3124)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_54 905 3124 (by decide +kernel))

theorem holds39_73 : Block.ok 12 data39_73 :=
  Block.pass (b := (Block.add (Block.part data40_53 1661 2392) (Block.part data40_54 0 905))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_53 1661 2392 (by decide +kernel)) (Block.ok.part holds40_54 0 905 (by decide +kernel)))

theorem holds39_72 : Block.ok 12 data39_72 :=
  Block.pass (b := (Block.add (Block.part data40_52 2240 1812) (Block.part data40_53 0 1661))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_52 2240 1812 (by decide +kernel)) (Block.ok.part holds40_53 0 1661 (by decide +kernel)))

theorem holds39_71 : Block.ok 12 data39_71 :=
  Block.pass (b := (Block.add (Block.part data40_51 2920 1133) (Block.part data40_52 0 2240))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_51 2920 1133 (by decide +kernel)) (Block.ok.part holds40_52 0 2240 (by decide +kernel)))

theorem holds39_70 : Block.ok 12 data39_70 :=
  Block.pass (b := (Block.add (Block.part data40_50 3783 269) (Block.part data40_51 0 2920))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_50 3783 269 (by decide +kernel)) (Block.ok.part holds40_51 0 2920 (by decide +kernel)))

theorem holds39_69 : Block.ok 12 data39_69 :=
  Block.pass (b := (Block.part data40_50 879 2904)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_50 879 2904 (by decide +kernel))

theorem holds39_68 : Block.ok 12 data39_68 :=
  Block.pass (b := (Block.add (Block.part data40_49 2098 1955) (Block.part data40_50 0 879))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_49 2098 1955 (by decide +kernel)) (Block.ok.part holds40_50 0 879 (by decide +kernel)))

theorem holds39_67 : Block.ok 12 data39_67 :=
  Block.pass (b := (Block.add (Block.part data40_48 3286 766) (Block.part data40_49 0 2098))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_48 3286 766 (by decide +kernel)) (Block.ok.part holds40_49 0 2098 (by decide +kernel)))

theorem holds39_66 : Block.ok 12 data39_66 :=
  Block.pass (b := (Block.part data40_48 363 2923)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_48 363 2923 (by decide +kernel))

theorem holds39_65 : Block.ok 12 data39_65 :=
  Block.pass (b := (Block.add (Block.part data40_47 1471 2581) (Block.part data40_48 0 363))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_47 1471 2581 (by decide +kernel)) (Block.ok.part holds40_48 0 363 (by decide +kernel)))

theorem holds39_64 : Block.ok 12 data39_64 :=
  Block.pass (b := (Block.add (Block.part data40_46 2665 1388) (Block.part data40_47 0 1471))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_46 2665 1388 (by decide +kernel)) (Block.ok.part holds40_47 0 1471 (by decide +kernel)))

theorem holds39_63 : Block.ok 12 data39_63 :=
  Block.pass (b := (Block.add (Block.part data40_45 3729 323) (Block.part data40_46 0 2665))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_45 3729 323 (by decide +kernel)) (Block.ok.part holds40_46 0 2665 (by decide +kernel)))

theorem holds39_62 : Block.ok 12 data39_62 :=
  Block.pass (b := (Block.part data40_45 659 3070)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_45 659 3070 (by decide +kernel))

theorem holds39_61 : Block.ok 12 data39_61 :=
  Block.pass (b := (Block.add (Block.part data40_44 1801 2252) (Block.part data40_45 0 659))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_44 1801 2252 (by decide +kernel)) (Block.ok.part holds40_45 0 659 (by decide +kernel)))

theorem holds39_60 : Block.ok 12 data39_60 :=
  Block.pass (b := (Block.add (Block.part data40_43 2808 1244) (Block.part data40_44 0 1801))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_43 2808 1244 (by decide +kernel)) (Block.ok.part holds40_44 0 1801 (by decide +kernel)))

theorem holds39_59 : Block.ok 12 data39_59 :=
  Block.pass (b := (Block.add (Block.part data40_42 3831 222) (Block.part data40_43 0 2808))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_42 3831 222 (by decide +kernel)) (Block.ok.part holds40_43 0 2808 (by decide +kernel)))

theorem holds39_58 : Block.ok 12 data39_58 :=
  Block.pass (b := (Block.part data40_42 849 2982)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_42 849 2982 (by decide +kernel))

theorem holds39_57 : Block.ok 12 data39_57 :=
  Block.pass (b := (Block.add (Block.part data40_41 1958 2094) (Block.part data40_42 0 849))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_41 1958 2094 (by decide +kernel)) (Block.ok.part holds40_42 0 849 (by decide +kernel)))

theorem holds39_56 : Block.ok 12 data39_56 :=
  Block.pass (b := (Block.add (Block.part data40_40 3212 841) (Block.part data40_41 0 1958))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_40 3212 841 (by decide +kernel)) (Block.ok.part holds40_41 0 1958 (by decide +kernel)))
