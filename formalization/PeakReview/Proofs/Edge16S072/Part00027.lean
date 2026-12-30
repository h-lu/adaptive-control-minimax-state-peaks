module

public import PeakReview.Proofs.Edge16S072.Part00020

/-! Terminal root 16. The kernel checks every transition on 168,152 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_73 : Block.ok 16 data19_73 :=
  Block.pass (b := (Block.add (Block.part data20_76 571 3448) (Block.part data20_77 0 778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_76 571 3448 (by decide +kernel)) (Block.ok.part holds20_77 0 778 (by decide +kernel)))

theorem holds19_72 : Block.ok 16 data19_72 :=
  Block.pass (b := (Block.add (Block.part data20_75 382 3637) (Block.part data20_76 0 571))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_75 382 3637 (by decide +kernel)) (Block.ok.part holds20_76 0 571 (by decide +kernel)))

theorem holds19_71 : Block.ok 16 data19_71 :=
  Block.pass (b := (Block.add (Block.part data20_74 221 3798) (Block.part data20_75 0 382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_74 221 3798 (by decide +kernel)) (Block.ok.part holds20_75 0 382 (by decide +kernel)))

theorem holds19_70 : Block.ok 16 data19_70 :=
  Block.pass (b := (Block.add (Block.part data20_72 3961 58) (Block.add data20_73 (Block.part data20_74 0 221)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_72 3961 58 (by decide +kernel)) (Block.ok.add holds20_73 (Block.ok.part holds20_74 0 221 (by decide +kernel))))

theorem holds19_69 : Block.ok 16 data19_69 :=
  Block.pass (b := (Block.add (Block.part data20_71 3693 326) (Block.part data20_72 0 3961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_71 3693 326 (by decide +kernel)) (Block.ok.part holds20_72 0 3961 (by decide +kernel)))

theorem holds19_68 : Block.ok 16 data19_68 :=
  Block.pass (b := (Block.add (Block.part data20_70 3314 705) (Block.part data20_71 0 3693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_70 3314 705 (by decide +kernel)) (Block.ok.part holds20_71 0 3693 (by decide +kernel)))

theorem holds19_67 : Block.ok 16 data19_67 :=
  Block.pass (b := (Block.add (Block.part data20_69 2968 1051) (Block.part data20_70 0 3314))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_69 2968 1051 (by decide +kernel)) (Block.ok.part holds20_70 0 3314 (by decide +kernel)))

theorem holds19_66 : Block.ok 16 data19_66 :=
  Block.pass (b := (Block.add (Block.part data20_68 2537 1481) (Block.part data20_69 0 2968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_68 2537 1481 (by decide +kernel)) (Block.ok.part holds20_69 0 2968 (by decide +kernel)))

theorem holds19_65 : Block.ok 16 data19_65 :=
  Block.pass (b := (Block.add (Block.part data20_67 2082 1937) (Block.part data20_68 0 2537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_67 2082 1937 (by decide +kernel)) (Block.ok.part holds20_68 0 2537 (by decide +kernel)))

theorem holds19_64 : Block.ok 16 data19_64 :=
  Block.pass (b := (Block.add (Block.part data20_66 1573 2446) (Block.part data20_67 0 2082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_66 1573 2446 (by decide +kernel)) (Block.ok.part holds20_67 0 2082 (by decide +kernel)))

theorem holds19_63 : Block.ok 16 data19_63 :=
  Block.pass (b := (Block.add (Block.part data20_65 1287 2732) (Block.part data20_66 0 1573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_65 1287 2732 (by decide +kernel)) (Block.ok.part holds20_66 0 1573 (by decide +kernel)))

theorem holds19_62 : Block.ok 16 data19_62 :=
  Block.pass (b := (Block.add (Block.part data20_64 929 3090) (Block.part data20_65 0 1287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_64 929 3090 (by decide +kernel)) (Block.ok.part holds20_65 0 1287 (by decide +kernel)))

theorem holds19_61 : Block.ok 16 data19_61 :=
  Block.pass (b := (Block.add (Block.part data20_63 662 3357) (Block.part data20_64 0 929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_63 662 3357 (by decide +kernel)) (Block.ok.part holds20_64 0 929 (by decide +kernel)))

theorem holds19_60 : Block.ok 16 data19_60 :=
  Block.pass (b := (Block.add (Block.part data20_62 396 3623) (Block.part data20_63 0 662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_62 396 3623 (by decide +kernel)) (Block.ok.part holds20_63 0 662 (by decide +kernel)))

theorem holds19_59 : Block.ok 16 data19_59 :=
  Block.pass (b := (Block.add (Block.part data20_61 207 3812) (Block.part data20_62 0 396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_61 207 3812 (by decide +kernel)) (Block.ok.part holds20_62 0 396 (by decide +kernel)))

theorem holds19_58 : Block.ok 16 data19_58 :=
  Block.pass (b := (Block.add (Block.part data20_60 22 3997) (Block.part data20_61 0 207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_60 22 3997 (by decide +kernel)) (Block.ok.part holds20_61 0 207 (by decide +kernel)))

theorem holds19_57 : Block.ok 16 data19_57 :=
  Block.pass (b := (Block.add (Block.part data20_58 3785 234) (Block.add data20_59 (Block.part data20_60 0 22)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_58 3785 234 (by decide +kernel)) (Block.ok.add holds20_59 (Block.ok.part holds20_60 0 22 (by decide +kernel))))

theorem holds19_56 : Block.ok 16 data19_56 :=
  Block.pass (b := (Block.add (Block.part data20_57 3559 460) (Block.part data20_58 0 3785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_57 3559 460 (by decide +kernel)) (Block.ok.part holds20_58 0 3785 (by decide +kernel)))

theorem holds19_55 : Block.ok 16 data19_55 :=
  Block.pass (b := (Block.add (Block.part data20_56 3329 690) (Block.part data20_57 0 3559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_56 3329 690 (by decide +kernel)) (Block.ok.part holds20_57 0 3559 (by decide +kernel)))

theorem holds19_54 : Block.ok 16 data19_54 :=
  Block.pass (b := (Block.add (Block.part data20_55 3121 898) (Block.part data20_56 0 3329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_55 3121 898 (by decide +kernel)) (Block.ok.part holds20_56 0 3329 (by decide +kernel)))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part data20_54 2959 1060) (Block.part data20_55 0 3121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_54 2959 1060 (by decide +kernel)) (Block.ok.part holds20_55 0 3121 (by decide +kernel)))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_53 2681 1338) (Block.part data20_54 0 2959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 2681 1338 (by decide +kernel)) (Block.ok.part holds20_54 0 2959 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part data20_52 2447 1572) (Block.part data20_53 0 2681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 2447 1572 (by decide +kernel)) (Block.ok.part holds20_53 0 2681 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_51 2176 1842) (Block.part data20_52 0 2447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 2176 1842 (by decide +kernel)) (Block.ok.part holds20_52 0 2447 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_50 1733 2286) (Block.part data20_51 0 2176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 1733 2286 (by decide +kernel)) (Block.ok.part holds20_51 0 2176 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_49 1388 2631) (Block.part data20_50 0 1733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 1388 2631 (by decide +kernel)) (Block.ok.part holds20_50 0 1733 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_48 1051 2968) (Block.part data20_49 0 1388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 1051 2968 (by decide +kernel)) (Block.ok.part holds20_49 0 1388 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_47 709 3310) (Block.part data20_48 0 1051))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 709 3310 (by decide +kernel)) (Block.ok.part holds20_48 0 1051 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_46 236 3783) (Block.part data20_47 0 709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 236 3783 (by decide +kernel)) (Block.ok.part holds20_47 0 709 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_44 3843 176) (Block.add data20_45 (Block.part data20_46 0 236)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 3843 176 (by decide +kernel)) (Block.ok.add holds20_45 (Block.ok.part holds20_46 0 236 (by decide +kernel))))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_43 3515 504) (Block.part data20_44 0 3843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 3515 504 (by decide +kernel)) (Block.ok.part holds20_44 0 3843 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_42 3078 941) (Block.part data20_43 0 3515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 3078 941 (by decide +kernel)) (Block.ok.part holds20_43 0 3515 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_41 2672 1347) (Block.part data20_42 0 3078))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 2672 1347 (by decide +kernel)) (Block.ok.part holds20_42 0 3078 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_40 2208 1811) (Block.part data20_41 0 2672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 2208 1811 (by decide +kernel)) (Block.ok.part holds20_41 0 2672 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_39 1742 2277) (Block.part data20_40 0 2208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 1742 2277 (by decide +kernel)) (Block.ok.part holds20_40 0 2208 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_38 1383 2636) (Block.part data20_39 0 1742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 1383 2636 (by decide +kernel)) (Block.ok.part holds20_39 0 1742 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_37 1039 2980) (Block.part data20_38 0 1383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 1039 2980 (by decide +kernel)) (Block.ok.part holds20_38 0 1383 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_36 892 3127) (Block.part data20_37 0 1039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 892 3127 (by decide +kernel)) (Block.ok.part holds20_37 0 1039 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_35 584 3435) (Block.part data20_36 0 892))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 584 3435 (by decide +kernel)) (Block.ok.part holds20_36 0 892 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_34 187 3831) (Block.part data20_35 0 584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 187 3831 (by decide +kernel)) (Block.ok.part holds20_35 0 584 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_32 3884 135) (Block.add data20_33 (Block.part data20_34 0 187)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 3884 135 (by decide +kernel)) (Block.ok.add holds20_33 (Block.ok.part holds20_34 0 187 (by decide +kernel))))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_31 3629 390) (Block.part data20_32 0 3884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 3629 390 (by decide +kernel)) (Block.ok.part holds20_32 0 3884 (by decide +kernel)))
