module

public import PeakReview.Proofs.Press8.Part00085

/-! Terminal root 8. The kernel checks every transition on 147,411 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds39_72 : Block.ok 8 data39_72 :=
  Block.pass (b := (Block.part data40_59 238 3598)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_59 238 3598 (by decide +kernel))

theorem holds39_71 : Block.ok 8 data39_71 :=
  Block.pass (b := (Block.add (Block.part data40_58 969 3100) (Block.part data40_59 0 238))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_58 969 3100 (by decide +kernel)) (Block.ok.part holds40_59 0 238 (by decide +kernel)))

theorem holds39_70 : Block.ok 8 data39_70 :=
  Block.pass (b := (Block.add (Block.part data40_57 1504 2566) (Block.part data40_58 0 969))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_57 1504 2566 (by decide +kernel)) (Block.ok.part holds40_58 0 969 (by decide +kernel)))

theorem holds39_69 : Block.ok 8 data39_69 :=
  Block.pass (b := (Block.add (Block.part data40_56 1987 2082) (Block.part data40_57 0 1504))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_56 1987 2082 (by decide +kernel)) (Block.ok.part holds40_57 0 1504 (by decide +kernel)))

theorem holds39_68 : Block.ok 8 data39_68 :=
  Block.pass (b := (Block.add (Block.part data40_55 2662 1407) (Block.part data40_56 0 1987))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_55 2662 1407 (by decide +kernel)) (Block.ok.part holds40_56 0 1987 (by decide +kernel)))

theorem holds39_67 : Block.ok 8 data39_67 :=
  Block.pass (b := (Block.add (Block.part data40_54 3137 932) (Block.part data40_55 0 2662))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_54 3137 932 (by decide +kernel)) (Block.ok.part holds40_55 0 2662 (by decide +kernel)))

theorem holds39_66 : Block.ok 8 data39_66 :=
  Block.pass (b := (Block.add (Block.part data40_53 3484 585) (Block.part data40_54 0 3137))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_53 3484 585 (by decide +kernel)) (Block.ok.part holds40_54 0 3137 (by decide +kernel)))

theorem holds39_65 : Block.ok 8 data39_65 :=
  Block.pass (b := (Block.add (Block.part data40_52 3755 314) (Block.part data40_53 0 3484))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_52 3755 314 (by decide +kernel)) (Block.ok.part holds40_53 0 3484 (by decide +kernel)))

theorem holds39_64 : Block.ok 8 data39_64 :=
  Block.pass (b := (Block.add (Block.part data40_51 4023 46) (Block.part data40_52 0 3755))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_51 4023 46 (by decide +kernel)) (Block.ok.part holds40_52 0 3755 (by decide +kernel)))

theorem holds39_63 : Block.ok 8 data39_63 :=
  Block.pass (b := (Block.part data40_51 106 3917)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_51 106 3917 (by decide +kernel))

theorem holds39_62 : Block.ok 8 data39_62 :=
  Block.pass (b := (Block.add (Block.part data40_50 298 3772) (Block.part data40_51 0 106))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_50 298 3772 (by decide +kernel)) (Block.ok.part holds40_51 0 106 (by decide +kernel)))

theorem holds39_61 : Block.ok 8 data39_61 :=
  Block.pass (b := (Block.add (Block.part data40_49 632 3437) (Block.part data40_50 0 298))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_49 632 3437 (by decide +kernel)) (Block.ok.part holds40_50 0 298 (by decide +kernel)))

theorem holds39_60 : Block.ok 8 data39_60 :=
  Block.pass (b := (Block.add (Block.part data40_48 1204 2865) (Block.part data40_49 0 632))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_48 1204 2865 (by decide +kernel)) (Block.ok.part holds40_49 0 632 (by decide +kernel)))

theorem holds39_59 : Block.ok 8 data39_59 :=
  Block.pass (b := (Block.add (Block.part data40_47 1787 2282) (Block.part data40_48 0 1204))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_47 1787 2282 (by decide +kernel)) (Block.ok.part holds40_48 0 1204 (by decide +kernel)))

theorem holds39_58 : Block.ok 8 data39_58 :=
  Block.pass (b := (Block.add (Block.part data40_46 2431 1638) (Block.part data40_47 0 1787))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_46 2431 1638 (by decide +kernel)) (Block.ok.part holds40_47 0 1787 (by decide +kernel)))

theorem holds39_57 : Block.ok 8 data39_57 :=
  Block.pass (b := (Block.add (Block.part data40_45 3285 784) (Block.part data40_46 0 2431))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_45 3285 784 (by decide +kernel)) (Block.ok.part holds40_46 0 2431 (by decide +kernel)))

theorem holds39_56 : Block.ok 8 data39_56 :=
  Block.pass (b := (Block.part data40_45 85 3200)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_45 85 3200 (by decide +kernel))

theorem holds39_55 : Block.ok 8 data39_55 :=
  Block.pass (b := (Block.add (Block.part data40_44 1026 3043) (Block.part data40_45 0 85))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_44 1026 3043 (by decide +kernel)) (Block.ok.part holds40_45 0 85 (by decide +kernel)))

theorem holds39_54 : Block.ok 8 data39_54 :=
  Block.pass (b := (Block.add (Block.part data40_43 2058 2012) (Block.part data40_44 0 1026))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_43 2058 2012 (by decide +kernel)) (Block.ok.part holds40_44 0 1026 (by decide +kernel)))

theorem holds39_53 : Block.ok 8 data39_53 :=
  Block.pass (b := (Block.add (Block.part data40_42 3047 1022) (Block.part data40_43 0 2058))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_42 3047 1022 (by decide +kernel)) (Block.ok.part holds40_43 0 2058 (by decide +kernel)))

theorem holds39_52 : Block.ok 8 data39_52 :=
  Block.pass (b := (Block.add (Block.part data40_41 3959 110) (Block.part data40_42 0 3047))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_41 3959 110 (by decide +kernel)) (Block.ok.part holds40_42 0 3047 (by decide +kernel)))

theorem holds39_51 : Block.ok 8 data39_51 :=
  Block.pass (b := (Block.part data40_41 960 2999)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_41 960 2999 (by decide +kernel))

theorem holds39_50 : Block.ok 8 data39_50 :=
  Block.pass (b := (Block.add (Block.part data40_40 1753 2316) (Block.part data40_41 0 960))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_40 1753 2316 (by decide +kernel)) (Block.ok.part holds40_41 0 960 (by decide +kernel)))

theorem holds39_49 : Block.ok 8 data39_49 :=
  Block.pass (b := (Block.add (Block.part data40_39 2767 1302) (Block.part data40_40 0 1753))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_39 2767 1302 (by decide +kernel)) (Block.ok.part holds40_40 0 1753 (by decide +kernel)))

theorem holds39_48 : Block.ok 8 data39_48 :=
  Block.pass (b := (Block.add (Block.part data40_38 3606 463) (Block.part data40_39 0 2767))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_38 3606 463 (by decide +kernel)) (Block.ok.part holds40_39 0 2767 (by decide +kernel)))

theorem holds39_47 : Block.ok 8 data39_47 :=
  Block.pass (b := (Block.part data40_38 378 3228)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_38 378 3228 (by decide +kernel))

theorem holds39_46 : Block.ok 8 data39_46 :=
  Block.pass (b := (Block.add (Block.part data40_37 1134 2935) (Block.part data40_38 0 378))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_37 1134 2935 (by decide +kernel)) (Block.ok.part holds40_38 0 378 (by decide +kernel)))

theorem holds39_45 : Block.ok 8 data39_45 :=
  Block.pass (b := (Block.add (Block.part data40_36 1713 2356) (Block.part data40_37 0 1134))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_36 1713 2356 (by decide +kernel)) (Block.ok.part holds40_37 0 1134 (by decide +kernel)))

theorem holds39_44 : Block.ok 8 data39_44 :=
  Block.pass (b := (Block.add (Block.part data40_35 2530 1540) (Block.part data40_36 0 1713))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_35 2530 1540 (by decide +kernel)) (Block.ok.part holds40_36 0 1713 (by decide +kernel)))

theorem holds39_43 : Block.ok 8 data39_43 :=
  Block.pass (b := (Block.add (Block.part data40_34 3220 849) (Block.part data40_35 0 2530))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_34 3220 849 (by decide +kernel)) (Block.ok.part holds40_35 0 2530 (by decide +kernel)))

theorem holds39_42 : Block.ok 8 data39_42 :=
  Block.pass (b := (Block.add (Block.part data40_33 3921 148) (Block.part data40_34 0 3220))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_33 3921 148 (by decide +kernel)) (Block.ok.part holds40_34 0 3220 (by decide +kernel)))

theorem holds39_41 : Block.ok 8 data39_41 :=
  Block.pass (b := (Block.part data40_33 261 3660)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_33 261 3660 (by decide +kernel))

theorem holds39_40 : Block.ok 8 data39_40 :=
  Block.pass (b := (Block.add (Block.part data40_32 797 3272) (Block.part data40_33 0 261))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_32 797 3272 (by decide +kernel)) (Block.ok.part holds40_33 0 261 (by decide +kernel)))

theorem holds39_39 : Block.ok 8 data39_39 :=
  Block.pass (b := (Block.add (Block.part data40_31 1275 2794) (Block.part data40_32 0 797))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_31 1275 2794 (by decide +kernel)) (Block.ok.part holds40_32 0 797 (by decide +kernel)))

theorem holds39_38 : Block.ok 8 data39_38 :=
  Block.pass (b := (Block.add (Block.part data40_30 1678 2391) (Block.part data40_31 0 1275))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_30 1678 2391 (by decide +kernel)) (Block.ok.part holds40_31 0 1275 (by decide +kernel)))

theorem holds39_37 : Block.ok 8 data39_37 :=
  Block.pass (b := (Block.add (Block.part data40_29 2204 1865) (Block.part data40_30 0 1678))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_29 2204 1865 (by decide +kernel)) (Block.ok.part holds40_30 0 1678 (by decide +kernel)))
