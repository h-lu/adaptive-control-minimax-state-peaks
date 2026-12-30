module

public import PeakReview.Proofs.Edge16S107.Part00046

/-! Terminal root 16. The kernel checks every transition on 167,646 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_71 : Block.ok 16 data18_71 :=
  Block.pass (b := (Block.add (Block.part data19_93 377 3652) (Block.part data19_94 0 1527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_93 377 3652 (by decide +kernel)) (Block.ok.part holds19_94 0 1527 (by decide +kernel)))

theorem holds18_70 : Block.ok 16 data18_70 :=
  Block.pass (b := (Block.add (Block.part data19_91 3377 651) (Block.add data19_92 (Block.part data19_93 0 377)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_91 3377 651 (by decide +kernel)) (Block.ok.add holds19_92 (Block.ok.part holds19_93 0 377 (by decide +kernel))))

theorem holds18_69 : Block.ok 16 data18_69 :=
  Block.pass (b := (Block.add (Block.part data19_90 2139 1890) (Block.part data19_91 0 3377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_90 2139 1890 (by decide +kernel)) (Block.ok.part holds19_91 0 3377 (by decide +kernel)))

theorem holds18_68 : Block.ok 16 data18_68 :=
  Block.pass (b := (Block.add (Block.part data19_89 925 3104) (Block.part data19_90 0 2139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_89 925 3104 (by decide +kernel)) (Block.ok.part holds19_90 0 2139 (by decide +kernel)))

theorem holds18_67 : Block.ok 16 data18_67 :=
  Block.pass (b := (Block.add (Block.part data19_87 3742 287) (Block.add data19_88 (Block.part data19_89 0 925)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_87 3742 287 (by decide +kernel)) (Block.ok.add holds19_88 (Block.ok.part holds19_89 0 925 (by decide +kernel))))

theorem holds18_66 : Block.ok 16 data18_66 :=
  Block.pass (b := (Block.add (Block.part data19_86 2474 1555) (Block.part data19_87 0 3742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_86 2474 1555 (by decide +kernel)) (Block.ok.part holds19_87 0 3742 (by decide +kernel)))

theorem holds18_65 : Block.ok 16 data18_65 :=
  Block.pass (b := (Block.add (Block.part data19_85 1222 2806) (Block.part data19_86 0 2474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_85 1222 2806 (by decide +kernel)) (Block.ok.part holds19_86 0 2474 (by decide +kernel)))

theorem holds18_64 : Block.ok 16 data18_64 :=
  Block.pass (b := (Block.add (Block.part data19_83 3882 147) (Block.add data19_84 (Block.part data19_85 0 1222)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_83 3882 147 (by decide +kernel)) (Block.ok.add holds19_84 (Block.ok.part holds19_85 0 1222 (by decide +kernel))))

theorem holds18_63 : Block.ok 16 data18_63 :=
  Block.pass (b := (Block.add (Block.part data19_82 2447 1582) (Block.part data19_83 0 3882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_82 2447 1582 (by decide +kernel)) (Block.ok.part holds19_83 0 3882 (by decide +kernel)))

theorem holds18_62 : Block.ok 16 data18_62 :=
  Block.pass (b := (Block.add (Block.part data19_81 1235 2794) (Block.part data19_82 0 2447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_81 1235 2794 (by decide +kernel)) (Block.ok.part holds19_82 0 2447 (by decide +kernel)))

theorem holds18_61 : Block.ok 16 data18_61 :=
  Block.pass (b := (Block.add (Block.part data19_80 11 4017) (Block.part data19_81 0 1235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_80 11 4017 (by decide +kernel)) (Block.ok.part holds19_81 0 1235 (by decide +kernel)))

theorem holds18_60 : Block.ok 16 data18_60 :=
  Block.pass (b := (Block.add (Block.part data19_78 2639 1390) (Block.add data19_79 (Block.part data19_80 0 11)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_78 2639 1390 (by decide +kernel)) (Block.ok.add holds19_79 (Block.ok.part holds19_80 0 11 (by decide +kernel))))

theorem holds18_59 : Block.ok 16 data18_59 :=
  Block.pass (b := (Block.add (Block.part data19_77 1287 2742) (Block.part data19_78 0 2639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_77 1287 2742 (by decide +kernel)) (Block.ok.part holds19_78 0 2639 (by decide +kernel)))

theorem holds18_58 : Block.ok 16 data18_58 :=
  Block.pass (b := (Block.add (Block.part data19_75 3958 71) (Block.add data19_76 (Block.part data19_77 0 1287)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_75 3958 71 (by decide +kernel)) (Block.ok.add holds19_76 (Block.ok.part holds19_77 0 1287 (by decide +kernel))))

theorem holds18_57 : Block.ok 16 data18_57 :=
  Block.pass (b := (Block.add (Block.part data19_74 2501 1527) (Block.part data19_75 0 3958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_74 2501 1527 (by decide +kernel)) (Block.ok.part holds19_75 0 3958 (by decide +kernel)))

theorem holds18_56 : Block.ok 16 data18_56 :=
  Block.pass (b := (Block.add (Block.part data19_73 1022 3007) (Block.part data19_74 0 2501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_73 1022 3007 (by decide +kernel)) (Block.ok.part holds19_74 0 2501 (by decide +kernel)))

theorem holds18_55 : Block.ok 16 data18_55 :=
  Block.pass (b := (Block.add (Block.part data19_71 3580 449) (Block.add data19_72 (Block.part data19_73 0 1022)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_71 3580 449 (by decide +kernel)) (Block.ok.add holds19_72 (Block.ok.part holds19_73 0 1022 (by decide +kernel))))

theorem holds18_54 : Block.ok 16 data18_54 :=
  Block.pass (b := (Block.add (Block.part data19_70 2184 1845) (Block.part data19_71 0 3580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_70 2184 1845 (by decide +kernel)) (Block.ok.part holds19_71 0 3580 (by decide +kernel)))

theorem holds18_53 : Block.ok 16 data18_53 :=
  Block.pass (b := (Block.add (Block.part data19_69 637 3392) (Block.part data19_70 0 2184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_69 637 3392 (by decide +kernel)) (Block.ok.part holds19_70 0 2184 (by decide +kernel)))

theorem holds18_52 : Block.ok 16 data18_52 :=
  Block.pass (b := (Block.add (Block.part data19_67 3177 852) (Block.add data19_68 (Block.part data19_69 0 637)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_67 3177 852 (by decide +kernel)) (Block.ok.add holds19_68 (Block.ok.part holds19_69 0 637 (by decide +kernel))))

theorem holds18_51 : Block.ok 16 data18_51 :=
  Block.pass (b := (Block.add (Block.part data19_66 1668 2361) (Block.part data19_67 0 3177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_66 1668 2361 (by decide +kernel)) (Block.ok.part holds19_67 0 3177 (by decide +kernel)))

theorem holds18_50 : Block.ok 16 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_65 119 3910) (Block.part data19_66 0 1668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_65 119 3910 (by decide +kernel)) (Block.ok.part holds19_66 0 1668 (by decide +kernel)))

theorem holds18_49 : Block.ok 16 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_63 2563 1466) (Block.add data19_64 (Block.part data19_65 0 119)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_63 2563 1466 (by decide +kernel)) (Block.ok.add holds19_64 (Block.ok.part holds19_65 0 119 (by decide +kernel))))

theorem holds18_48 : Block.ok 16 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_62 1193 2835) (Block.part data19_63 0 2563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_62 1193 2835 (by decide +kernel)) (Block.ok.part holds19_63 0 2563 (by decide +kernel)))

theorem holds18_47 : Block.ok 16 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_60 3821 208) (Block.add data19_61 (Block.part data19_62 0 1193)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_60 3821 208 (by decide +kernel)) (Block.ok.add holds19_61 (Block.ok.part holds19_62 0 1193 (by decide +kernel))))

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_59 2327 1702) (Block.part data19_60 0 3821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_59 2327 1702 (by decide +kernel)) (Block.ok.part holds19_60 0 3821 (by decide +kernel)))

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_58 1043 2986) (Block.part data19_59 0 2327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_58 1043 2986 (by decide +kernel)) (Block.ok.part holds19_59 0 2327 (by decide +kernel)))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_56 3784 245) (Block.add data19_57 (Block.part data19_58 0 1043)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_56 3784 245 (by decide +kernel)) (Block.ok.add holds19_57 (Block.ok.part holds19_58 0 1043 (by decide +kernel))))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_55 2479 1550) (Block.part data19_56 0 3784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_55 2479 1550 (by decide +kernel)) (Block.ok.part holds19_56 0 3784 (by decide +kernel)))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_54 1129 2900) (Block.part data19_55 0 2479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_54 1129 2900 (by decide +kernel)) (Block.ok.part holds19_55 0 2479 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_52 3864 165) (Block.add data19_53 (Block.part data19_54 0 1129)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 3864 165 (by decide +kernel)) (Block.ok.add holds19_53 (Block.ok.part holds19_54 0 1129 (by decide +kernel))))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_51 2595 1433) (Block.part data19_52 0 3864))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 2595 1433 (by decide +kernel)) (Block.ok.part holds19_52 0 3864 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_50 1477 2552) (Block.part data19_51 0 2595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 1477 2552 (by decide +kernel)) (Block.ok.part holds19_51 0 2595 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_49 319 3710) (Block.part data19_50 0 1477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 319 3710 (by decide +kernel)) (Block.ok.part holds19_50 0 1477 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_47 3080 949) (Block.add data19_48 (Block.part data19_49 0 319)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 3080 949 (by decide +kernel)) (Block.ok.add holds19_48 (Block.ok.part holds19_49 0 319 (by decide +kernel))))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_46 1801 2228) (Block.part data19_47 0 3080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 1801 2228 (by decide +kernel)) (Block.ok.part holds19_47 0 3080 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_45 632 3396) (Block.part data19_46 0 1801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 632 3396 (by decide +kernel)) (Block.ok.part holds19_46 0 1801 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_43 3497 532) (Block.add data19_44 (Block.part data19_45 0 632)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 3497 532 (by decide +kernel)) (Block.ok.add holds19_44 (Block.ok.part holds19_45 0 632 (by decide +kernel))))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_42 2258 1771) (Block.part data19_43 0 3497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 2258 1771 (by decide +kernel)) (Block.ok.part holds19_43 0 3497 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_41 871 3158) (Block.part data19_42 0 2258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 871 3158 (by decide +kernel)) (Block.ok.part holds19_42 0 2258 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_39 3597 432) (Block.add data19_40 (Block.part data19_41 0 871)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 3597 432 (by decide +kernel)) (Block.ok.add holds19_40 (Block.ok.part holds19_41 0 871 (by decide +kernel))))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_38 2268 1761) (Block.part data19_39 0 3597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 2268 1761 (by decide +kernel)) (Block.ok.part holds19_39 0 3597 (by decide +kernel)))
