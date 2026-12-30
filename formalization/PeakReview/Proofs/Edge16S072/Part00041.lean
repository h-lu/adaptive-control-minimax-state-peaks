module

public import PeakReview.Proofs.Edge16S072.Part00034

/-! Terminal root 16. The kernel checks every transition on 167,728 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_73 : Block.ok 16 data18_73 :=
  Block.pass (b := (Block.add (Block.part data19_84 2516 1488) (Block.part data19_85 0 3275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_84 2516 1488 (by decide +kernel)) (Block.ok.part holds19_85 0 3275 (by decide +kernel)))

theorem holds18_72 : Block.ok 16 data18_72 :=
  Block.pass (b := (Block.add (Block.part data19_83 1735 2269) (Block.part data19_84 0 2516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_83 1735 2269 (by decide +kernel)) (Block.ok.part holds19_84 0 2516 (by decide +kernel)))

theorem holds18_71 : Block.ok 16 data18_71 :=
  Block.pass (b := (Block.add (Block.part data19_82 1030 2973) (Block.part data19_83 0 1735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_82 1030 2973 (by decide +kernel)) (Block.ok.part holds19_83 0 1735 (by decide +kernel)))

theorem holds18_70 : Block.ok 16 data18_70 :=
  Block.pass (b := (Block.add (Block.part data19_81 207 3797) (Block.part data19_82 0 1030))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_81 207 3797 (by decide +kernel)) (Block.ok.part holds19_82 0 1030 (by decide +kernel)))

theorem holds18_69 : Block.ok 16 data18_69 :=
  Block.pass (b := (Block.add (Block.part data19_79 3341 662) (Block.add data19_80 (Block.part data19_81 0 207)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_79 3341 662 (by decide +kernel)) (Block.ok.add holds19_80 (Block.ok.part holds19_81 0 207 (by decide +kernel))))

theorem holds18_68 : Block.ok 16 data18_68 :=
  Block.pass (b := (Block.add (Block.part data19_78 2325 1679) (Block.part data19_79 0 3341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_78 2325 1679 (by decide +kernel)) (Block.ok.part holds19_79 0 3341 (by decide +kernel)))

theorem holds18_67 : Block.ok 16 data18_67 :=
  Block.pass (b := (Block.add (Block.part data19_77 1499 2504) (Block.part data19_78 0 2325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_77 1499 2504 (by decide +kernel)) (Block.ok.part holds19_78 0 2325 (by decide +kernel)))

theorem holds18_66 : Block.ok 16 data18_66 :=
  Block.pass (b := (Block.add (Block.part data19_76 597 3407) (Block.part data19_77 0 1499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_76 597 3407 (by decide +kernel)) (Block.ok.part holds19_77 0 1499 (by decide +kernel)))

theorem holds18_65 : Block.ok 16 data18_65 :=
  Block.pass (b := (Block.add (Block.part data19_74 3598 405) (Block.add data19_75 (Block.part data19_76 0 597)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_74 3598 405 (by decide +kernel)) (Block.ok.add holds19_75 (Block.ok.part holds19_76 0 597 (by decide +kernel))))

theorem holds18_64 : Block.ok 16 data18_64 :=
  Block.pass (b := (Block.add (Block.part data19_73 2764 1240) (Block.part data19_74 0 3598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_73 2764 1240 (by decide +kernel)) (Block.ok.part holds19_74 0 3598 (by decide +kernel)))

theorem holds18_63 : Block.ok 16 data18_63 :=
  Block.pass (b := (Block.add (Block.part data19_72 1972 2031) (Block.part data19_73 0 2764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_72 1972 2031 (by decide +kernel)) (Block.ok.part holds19_73 0 2764 (by decide +kernel)))

theorem holds18_62 : Block.ok 16 data18_62 :=
  Block.pass (b := (Block.add (Block.part data19_71 1205 2799) (Block.part data19_72 0 1972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_71 1205 2799 (by decide +kernel)) (Block.ok.part holds19_72 0 1972 (by decide +kernel)))

theorem holds18_61 : Block.ok 16 data18_61 :=
  Block.pass (b := (Block.add (Block.part data19_70 470 3534) (Block.part data19_71 0 1205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_70 470 3534 (by decide +kernel)) (Block.ok.part holds19_71 0 1205 (by decide +kernel)))

theorem holds18_60 : Block.ok 16 data18_60 :=
  Block.pass (b := (Block.add (Block.part data19_68 3658 346) (Block.add data19_69 (Block.part data19_70 0 470)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_68 3658 346 (by decide +kernel)) (Block.ok.add holds19_69 (Block.ok.part holds19_70 0 470 (by decide +kernel))))

theorem holds18_59 : Block.ok 16 data18_59 :=
  Block.pass (b := (Block.add (Block.part data19_67 2716 1287) (Block.part data19_68 0 3658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_67 2716 1287 (by decide +kernel)) (Block.ok.part holds19_68 0 3658 (by decide +kernel)))

theorem holds18_58 : Block.ok 16 data18_58 :=
  Block.pass (b := (Block.add (Block.part data19_66 1828 2176) (Block.part data19_67 0 2716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_66 1828 2176 (by decide +kernel)) (Block.ok.part holds19_67 0 2716 (by decide +kernel)))

theorem holds18_57 : Block.ok 16 data18_57 :=
  Block.pass (b := (Block.add (Block.part data19_65 948 3056) (Block.part data19_66 0 1828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_65 948 3056 (by decide +kernel)) (Block.ok.part holds19_66 0 1828 (by decide +kernel)))

theorem holds18_56 : Block.ok 16 data18_56 :=
  Block.pass (b := (Block.add (Block.part data19_64 92 3911) (Block.part data19_65 0 948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_64 92 3911 (by decide +kernel)) (Block.ok.part holds19_65 0 948 (by decide +kernel)))

theorem holds18_55 : Block.ok 16 data18_55 :=
  Block.pass (b := (Block.add (Block.part data19_62 3387 617) (Block.add data19_63 (Block.part data19_64 0 92)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_62 3387 617 (by decide +kernel)) (Block.ok.add holds19_63 (Block.ok.part holds19_64 0 92 (by decide +kernel))))

theorem holds18_54 : Block.ok 16 data18_54 :=
  Block.pass (b := (Block.add (Block.part data19_61 2694 1309) (Block.part data19_62 0 3387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_61 2694 1309 (by decide +kernel)) (Block.ok.part holds19_62 0 3387 (by decide +kernel)))

theorem holds18_53 : Block.ok 16 data18_53 :=
  Block.pass (b := (Block.add (Block.part data19_60 2039 1965) (Block.part data19_61 0 2694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_60 2039 1965 (by decide +kernel)) (Block.ok.part holds19_61 0 2694 (by decide +kernel)))

theorem holds18_52 : Block.ok 16 data18_52 :=
  Block.pass (b := (Block.add (Block.part data19_59 1457 2546) (Block.part data19_60 0 2039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_59 1457 2546 (by decide +kernel)) (Block.ok.part holds19_60 0 2039 (by decide +kernel)))

theorem holds18_51 : Block.ok 16 data18_51 :=
  Block.pass (b := (Block.add (Block.part data19_58 717 3287) (Block.part data19_59 0 1457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_58 717 3287 (by decide +kernel)) (Block.ok.part holds19_59 0 1457 (by decide +kernel)))

theorem holds18_50 : Block.ok 16 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_57 126 3878) (Block.part data19_58 0 717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_57 126 3878 (by decide +kernel)) (Block.ok.part holds19_58 0 717 (by decide +kernel)))

theorem holds18_49 : Block.ok 16 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_55 3501 503) (Block.add data19_56 (Block.part data19_57 0 126)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_55 3501 503 (by decide +kernel)) (Block.ok.add holds19_56 (Block.ok.part holds19_57 0 126 (by decide +kernel))))

theorem holds18_48 : Block.ok 16 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_54 2806 1197) (Block.part data19_55 0 3501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_54 2806 1197 (by decide +kernel)) (Block.ok.part holds19_55 0 3501 (by decide +kernel)))

theorem holds18_47 : Block.ok 16 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_53 2213 1791) (Block.part data19_54 0 2806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_53 2213 1791 (by decide +kernel)) (Block.ok.part holds19_54 0 2806 (by decide +kernel)))

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_52 1616 2388) (Block.part data19_53 0 2213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 1616 2388 (by decide +kernel)) (Block.ok.part holds19_53 0 2213 (by decide +kernel)))

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_51 1108 2895) (Block.part data19_52 0 1616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 1108 2895 (by decide +kernel)) (Block.ok.part holds19_52 0 1616 (by decide +kernel)))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_50 443 3561) (Block.part data19_51 0 1108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 443 3561 (by decide +kernel)) (Block.ok.part holds19_51 0 1108 (by decide +kernel)))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_48 3654 350) (Block.add data19_49 (Block.part data19_50 0 443)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 3654 350 (by decide +kernel)) (Block.ok.add holds19_49 (Block.ok.part holds19_50 0 443 (by decide +kernel))))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_47 2973 1031) (Block.part data19_48 0 3654))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 2973 1031 (by decide +kernel)) (Block.ok.part holds19_48 0 3654 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_46 2261 1742) (Block.part data19_47 0 2973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 2261 1742 (by decide +kernel)) (Block.ok.part holds19_47 0 2973 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_45 1643 2361) (Block.part data19_46 0 2261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 1643 2361 (by decide +kernel)) (Block.ok.part holds19_46 0 2261 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_44 1001 3003) (Block.part data19_45 0 1643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 1001 3003 (by decide +kernel)) (Block.ok.part holds19_45 0 1643 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_43 180 3823) (Block.part data19_44 0 1001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 180 3823 (by decide +kernel)) (Block.ok.part holds19_44 0 1001 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_41 3663 340) (Block.add data19_42 (Block.part data19_43 0 180)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 3663 340 (by decide +kernel)) (Block.ok.add holds19_42 (Block.ok.part holds19_43 0 180 (by decide +kernel))))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_40 2980 1024) (Block.part data19_41 0 3663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 2980 1024 (by decide +kernel)) (Block.ok.part holds19_41 0 3663 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_39 2278 1726) (Block.part data19_40 0 2980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 2278 1726 (by decide +kernel)) (Block.ok.part holds19_40 0 2980 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_38 1653 2350) (Block.part data19_39 0 2278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 1653 2350 (by decide +kernel)) (Block.ok.part holds19_39 0 2278 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_37 850 3154) (Block.part data19_38 0 1653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 850 3154 (by decide +kernel)) (Block.ok.part holds19_38 0 1653 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_36 261 3742) (Block.part data19_37 0 850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 261 3742 (by decide +kernel)) (Block.ok.part holds19_37 0 850 (by decide +kernel)))
