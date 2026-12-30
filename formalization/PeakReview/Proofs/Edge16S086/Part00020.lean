module

public import PeakReview.Proofs.Edge16S086.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,603 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_76 : Block.ok 16 data20_76 :=
  Block.pass (b := (Block.add (Block.part data21_68 824 3167) (Block.part data21_69 0 342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_68 824 3167 (by decide +kernel)) (Block.ok.part holds21_69 0 342 (by decide +kernel)))

theorem holds20_75 : Block.ok 16 data20_75 :=
  Block.pass (b := (Block.add (Block.part data21_67 1378 2612) (Block.part data21_68 0 824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_67 1378 2612 (by decide +kernel)) (Block.ok.part holds21_68 0 824 (by decide +kernel)))

theorem holds20_74 : Block.ok 16 data20_74 :=
  Block.pass (b := (Block.add (Block.part data21_66 1928 2063) (Block.part data21_67 0 1378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_66 1928 2063 (by decide +kernel)) (Block.ok.part holds21_67 0 1378 (by decide +kernel)))

theorem holds20_73 : Block.ok 16 data20_73 :=
  Block.pass (b := (Block.add (Block.part data21_65 2383 1607) (Block.part data21_66 0 1928))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_65 2383 1607 (by decide +kernel)) (Block.ok.part holds21_66 0 1928 (by decide +kernel)))

theorem holds20_72 : Block.ok 16 data20_72 :=
  Block.pass (b := (Block.add (Block.part data21_64 2987 1004) (Block.part data21_65 0 2383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_64 2987 1004 (by decide +kernel)) (Block.ok.part holds21_65 0 2383 (by decide +kernel)))

theorem holds20_71 : Block.ok 16 data20_71 :=
  Block.pass (b := (Block.add (Block.part data21_63 3604 386) (Block.part data21_64 0 2987))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_63 3604 386 (by decide +kernel)) (Block.ok.part holds21_64 0 2987 (by decide +kernel)))

theorem holds20_70 : Block.ok 16 data20_70 :=
  Block.pass (b := (Block.part data21_63 188 3416)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_63 188 3416 (by decide +kernel))

theorem holds20_69 : Block.ok 16 data20_69 :=
  Block.pass (b := (Block.add (Block.part data21_62 603 3388) (Block.part data21_63 0 188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_62 603 3388 (by decide +kernel)) (Block.ok.part holds21_63 0 188 (by decide +kernel)))

theorem holds20_68 : Block.ok 16 data20_68 :=
  Block.pass (b := (Block.add (Block.part data21_61 973 3017) (Block.part data21_62 0 603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_61 973 3017 (by decide +kernel)) (Block.ok.part holds21_62 0 603 (by decide +kernel)))

theorem holds20_67 : Block.ok 16 data20_67 :=
  Block.pass (b := (Block.add (Block.part data21_60 1475 2516) (Block.part data21_61 0 973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_60 1475 2516 (by decide +kernel)) (Block.ok.part holds21_61 0 973 (by decide +kernel)))

theorem holds20_66 : Block.ok 16 data20_66 :=
  Block.pass (b := (Block.add (Block.part data21_59 1927 2063) (Block.part data21_60 0 1475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_59 1927 2063 (by decide +kernel)) (Block.ok.part holds21_60 0 1475 (by decide +kernel)))

theorem holds20_65 : Block.ok 16 data20_65 :=
  Block.pass (b := (Block.add (Block.part data21_58 2230 1761) (Block.part data21_59 0 1927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_58 2230 1761 (by decide +kernel)) (Block.ok.part holds21_59 0 1927 (by decide +kernel)))

theorem holds20_64 : Block.ok 16 data20_64 :=
  Block.pass (b := (Block.add (Block.part data21_57 2660 1330) (Block.part data21_58 0 2230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_57 2660 1330 (by decide +kernel)) (Block.ok.part holds21_58 0 2230 (by decide +kernel)))

theorem holds20_63 : Block.ok 16 data20_63 :=
  Block.pass (b := (Block.add (Block.part data21_56 3175 816) (Block.part data21_57 0 2660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_56 3175 816 (by decide +kernel)) (Block.ok.part holds21_57 0 2660 (by decide +kernel)))

theorem holds20_62 : Block.ok 16 data20_62 :=
  Block.pass (b := (Block.add (Block.part data21_55 3819 172) (Block.part data21_56 0 3175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_55 3819 172 (by decide +kernel)) (Block.ok.part holds21_56 0 3175 (by decide +kernel)))

theorem holds20_61 : Block.ok 16 data20_61 :=
  Block.pass (b := (Block.part data21_55 474 3345)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_55 474 3345 (by decide +kernel))

theorem holds20_60 : Block.ok 16 data20_60 :=
  Block.pass (b := (Block.add (Block.part data21_54 863 3127) (Block.part data21_55 0 474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_54 863 3127 (by decide +kernel)) (Block.ok.part holds21_55 0 474 (by decide +kernel)))

theorem holds20_59 : Block.ok 16 data20_59 :=
  Block.pass (b := (Block.add (Block.part data21_53 1306 2685) (Block.part data21_54 0 863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_53 1306 2685 (by decide +kernel)) (Block.ok.part holds21_54 0 863 (by decide +kernel)))

theorem holds20_58 : Block.ok 16 data20_58 :=
  Block.pass (b := (Block.add (Block.part data21_52 1716 2274) (Block.part data21_53 0 1306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_52 1716 2274 (by decide +kernel)) (Block.ok.part holds21_53 0 1306 (by decide +kernel)))

theorem holds20_57 : Block.ok 16 data20_57 :=
  Block.pass (b := (Block.add (Block.part data21_51 2211 1780) (Block.part data21_52 0 1716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_51 2211 1780 (by decide +kernel)) (Block.ok.part holds21_52 0 1716 (by decide +kernel)))

theorem holds20_56 : Block.ok 16 data20_56 :=
  Block.pass (b := (Block.add (Block.part data21_50 2702 1288) (Block.part data21_51 0 2211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_50 2702 1288 (by decide +kernel)) (Block.ok.part holds21_51 0 2211 (by decide +kernel)))

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.add (Block.part data21_49 3112 879) (Block.part data21_50 0 2702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_49 3112 879 (by decide +kernel)) (Block.ok.part holds21_50 0 2702 (by decide +kernel)))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part data21_48 3516 474) (Block.part data21_49 0 3112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_48 3516 474 (by decide +kernel)) (Block.ok.part holds21_49 0 3112 (by decide +kernel)))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part data21_47 3898 93) (Block.part data21_48 0 3516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 3898 93 (by decide +kernel)) (Block.ok.part holds21_48 0 3516 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.part data21_47 413 3485)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_47 413 3485 (by decide +kernel))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_46 886 3104) (Block.part data21_47 0 413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 886 3104 (by decide +kernel)) (Block.ok.part holds21_47 0 413 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_45 1331 2660) (Block.part data21_46 0 886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 1331 2660 (by decide +kernel)) (Block.ok.part holds21_46 0 886 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_44 1796 2194) (Block.part data21_45 0 1331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 1796 2194 (by decide +kernel)) (Block.ok.part holds21_45 0 1331 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part data21_43 2327 1664) (Block.part data21_44 0 1796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 2327 1664 (by decide +kernel)) (Block.ok.part holds21_44 0 1796 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_42 2808 1182) (Block.part data21_43 0 2327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 2808 1182 (by decide +kernel)) (Block.ok.part holds21_43 0 2327 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_41 3370 621) (Block.part data21_42 0 2808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 3370 621 (by decide +kernel)) (Block.ok.part holds21_42 0 2808 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.part data21_41 44 3326)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_41 44 3326 (by decide +kernel))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_40 676 3314) (Block.part data21_41 0 44))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 676 3314 (by decide +kernel)) (Block.ok.part holds21_41 0 44 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_39 1244 2747) (Block.part data21_40 0 676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 1244 2747 (by decide +kernel)) (Block.ok.part holds21_40 0 676 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_38 1878 2112) (Block.part data21_39 0 1244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 1878 2112 (by decide +kernel)) (Block.ok.part holds21_39 0 1244 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_37 2472 1519) (Block.part data21_38 0 1878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 2472 1519 (by decide +kernel)) (Block.ok.part holds21_38 0 1878 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_36 2965 1026) (Block.part data21_37 0 2472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 2965 1026 (by decide +kernel)) (Block.ok.part holds21_37 0 2472 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_35 3366 624) (Block.part data21_36 0 2965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 3366 624 (by decide +kernel)) (Block.ok.part holds21_36 0 2965 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_34 3661 330) (Block.part data21_35 0 3366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 3661 330 (by decide +kernel)) (Block.ok.part holds21_35 0 3366 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.part data21_34 91 3570)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_34 91 3570 (by decide +kernel))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_33 810 3180) (Block.part data21_34 0 91))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 810 3180 (by decide +kernel)) (Block.ok.part holds21_34 0 91 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_32 1337 2654) (Block.part data21_33 0 810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 1337 2654 (by decide +kernel)) (Block.ok.part holds21_33 0 810 (by decide +kernel)))
