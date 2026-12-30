module

public import PeakReview.Proofs.Edge16S107.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,772 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_98 : Block.ok 16 data20_98 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S008.data0_3 1349 2455) (Block.part Edge16S107S008.data0_4 0 1775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S008.holds0_3 1349 2455 (by decide +kernel)) (Block.ok.part Edge16S107S008.holds0_4 0 1775 (by decide +kernel)))

theorem holds20_97 : Block.ok 16 data20_97 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S008.data0_2 1010 2795) (Block.part Edge16S107S008.data0_3 0 1349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S008.holds0_2 1010 2795 (by decide +kernel)) (Block.ok.part Edge16S107S008.holds0_3 0 1349 (by decide +kernel)))

theorem holds20_96 : Block.ok 16 data20_96 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S008.data0_1 681 3123) (Block.part Edge16S107S008.data0_2 0 1010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S008.holds0_1 681 3123 (by decide +kernel)) (Block.ok.part Edge16S107S008.holds0_2 0 1010 (by decide +kernel)))

theorem holds20_95 : Block.ok 16 data20_95 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S008.data0_0 256 3548) (Block.part Edge16S107S008.data0_1 0 681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S008.holds0_0 256 3548 (by decide +kernel)) (Block.ok.part Edge16S107S008.holds0_1 0 681 (by decide +kernel)))

theorem holds20_94 : Block.ok 16 data20_94 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S007.data0_11 3625 179) (Block.add Edge16S107S007.data0_12 (Block.part Edge16S107S008.data0_0 0 256)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S007.holds0_11 3625 179 (by decide +kernel)) (Block.ok.add Edge16S107S007.holds0_12 (Block.ok.part Edge16S107S008.holds0_0 0 256 (by decide +kernel))))

theorem holds20_93 : Block.ok 16 data20_93 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S007.data0_10 3228 577) (Block.part Edge16S107S007.data0_11 0 3625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S007.holds0_10 3228 577 (by decide +kernel)) (Block.ok.part Edge16S107S007.holds0_11 0 3625 (by decide +kernel)))

theorem holds20_92 : Block.ok 16 data20_92 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S007.data0_9 2781 1023) (Block.part Edge16S107S007.data0_10 0 3228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S007.holds0_9 2781 1023 (by decide +kernel)) (Block.ok.part Edge16S107S007.holds0_10 0 3228 (by decide +kernel)))

theorem holds20_91 : Block.ok 16 data20_91 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S007.data0_8 2409 1396) (Block.part Edge16S107S007.data0_9 0 2781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S007.holds0_8 2409 1396 (by decide +kernel)) (Block.ok.part Edge16S107S007.holds0_9 0 2781 (by decide +kernel)))

theorem holds20_90 : Block.ok 16 data20_90 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S007.data0_7 1919 1885) (Block.part Edge16S107S007.data0_8 0 2409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S007.holds0_7 1919 1885 (by decide +kernel)) (Block.ok.part Edge16S107S007.holds0_8 0 2409 (by decide +kernel)))

theorem holds20_89 : Block.ok 16 data20_89 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S007.data0_6 1385 2420) (Block.part Edge16S107S007.data0_7 0 1919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S007.holds0_6 1385 2420 (by decide +kernel)) (Block.ok.part Edge16S107S007.holds0_7 0 1919 (by decide +kernel)))

theorem holds20_88 : Block.ok 16 data20_88 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S007.data0_5 769 3035) (Block.part Edge16S107S007.data0_6 0 1385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S007.holds0_5 769 3035 (by decide +kernel)) (Block.ok.part Edge16S107S007.holds0_6 0 1385 (by decide +kernel)))

theorem holds20_87 : Block.ok 16 data20_87 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S007.data0_4 142 3663) (Block.part Edge16S107S007.data0_5 0 769))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S007.holds0_4 142 3663 (by decide +kernel)) (Block.ok.part Edge16S107S007.holds0_5 0 769 (by decide +kernel)))

theorem holds20_86 : Block.ok 16 data20_86 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S007.data0_2 3456 349) (Block.add Edge16S107S007.data0_3 (Block.part Edge16S107S007.data0_4 0 142)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S007.holds0_2 3456 349 (by decide +kernel)) (Block.ok.add Edge16S107S007.holds0_3 (Block.ok.part Edge16S107S007.holds0_4 0 142 (by decide +kernel))))

theorem holds20_85 : Block.ok 16 data20_85 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S007.data0_1 3023 781) (Block.part Edge16S107S007.data0_2 0 3456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S007.holds0_1 3023 781 (by decide +kernel)) (Block.ok.part Edge16S107S007.holds0_2 0 3456 (by decide +kernel)))

theorem holds20_84 : Block.ok 16 data20_84 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S007.data0_0 2377 1427) (Block.part Edge16S107S007.data0_1 0 3023))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S007.holds0_0 2377 1427 (by decide +kernel)) (Block.ok.part Edge16S107S007.holds0_1 0 3023 (by decide +kernel)))

theorem holds20_83 : Block.ok 16 data20_83 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S006.data0_12 1865 1940) (Block.part Edge16S107S007.data0_0 0 2377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S006.holds0_12 1865 1940 (by decide +kernel)) (Block.ok.part Edge16S107S007.holds0_0 0 2377 (by decide +kernel)))

theorem holds20_82 : Block.ok 16 data20_82 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S006.data0_11 1291 2513) (Block.part Edge16S107S006.data0_12 0 1865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S006.holds0_11 1291 2513 (by decide +kernel)) (Block.ok.part Edge16S107S006.holds0_12 0 1865 (by decide +kernel)))

theorem holds20_81 : Block.ok 16 data20_81 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S006.data0_10 859 2946) (Block.part Edge16S107S006.data0_11 0 1291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S006.holds0_10 859 2946 (by decide +kernel)) (Block.ok.part Edge16S107S006.holds0_11 0 1291 (by decide +kernel)))

theorem holds20_80 : Block.ok 16 data20_80 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S006.data0_9 314 3490) (Block.part Edge16S107S006.data0_10 0 859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S006.holds0_9 314 3490 (by decide +kernel)) (Block.ok.part Edge16S107S006.holds0_10 0 859 (by decide +kernel)))

theorem holds20_79 : Block.ok 16 data20_79 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S006.data0_7 3522 282) (Block.add Edge16S107S006.data0_8 (Block.part Edge16S107S006.data0_9 0 314)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S006.holds0_7 3522 282 (by decide +kernel)) (Block.ok.add Edge16S107S006.holds0_8 (Block.ok.part Edge16S107S006.holds0_9 0 314 (by decide +kernel))))

theorem holds20_78 : Block.ok 16 data20_78 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S006.data0_6 2890 915) (Block.part Edge16S107S006.data0_7 0 3522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S006.holds0_6 2890 915 (by decide +kernel)) (Block.ok.part Edge16S107S006.holds0_7 0 3522 (by decide +kernel)))

theorem holds20_77 : Block.ok 16 data20_77 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S006.data0_5 2437 1367) (Block.part Edge16S107S006.data0_6 0 2890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S006.holds0_5 2437 1367 (by decide +kernel)) (Block.ok.part Edge16S107S006.holds0_6 0 2890 (by decide +kernel)))

theorem holds20_76 : Block.ok 16 data20_76 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S006.data0_4 1943 1862) (Block.part Edge16S107S006.data0_5 0 2437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S006.holds0_4 1943 1862 (by decide +kernel)) (Block.ok.part Edge16S107S006.holds0_5 0 2437 (by decide +kernel)))

theorem holds20_75 : Block.ok 16 data20_75 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S006.data0_3 1382 2422) (Block.part Edge16S107S006.data0_4 0 1943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S006.holds0_3 1382 2422 (by decide +kernel)) (Block.ok.part Edge16S107S006.holds0_4 0 1943 (by decide +kernel)))

theorem holds20_74 : Block.ok 16 data20_74 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S006.data0_2 817 2988) (Block.part Edge16S107S006.data0_3 0 1382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S006.holds0_2 817 2988 (by decide +kernel)) (Block.ok.part Edge16S107S006.holds0_3 0 1382 (by decide +kernel)))

theorem holds20_73 : Block.ok 16 data20_73 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S006.data0_1 210 3594) (Block.part Edge16S107S006.data0_2 0 817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S006.holds0_1 210 3594 (by decide +kernel)) (Block.ok.part Edge16S107S006.holds0_2 0 817 (by decide +kernel)))

theorem holds20_72 : Block.ok 16 data20_72 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S005.data0_12 3648 157) (Block.add Edge16S107S006.data0_0 (Block.part Edge16S107S006.data0_1 0 210)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S005.holds0_12 3648 157 (by decide +kernel)) (Block.ok.add Edge16S107S006.holds0_0 (Block.ok.part Edge16S107S006.holds0_1 0 210 (by decide +kernel))))

theorem holds20_71 : Block.ok 16 data20_71 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S005.data0_11 3214 590) (Block.part Edge16S107S005.data0_12 0 3648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S005.holds0_11 3214 590 (by decide +kernel)) (Block.ok.part Edge16S107S005.holds0_12 0 3648 (by decide +kernel)))

theorem holds20_70 : Block.ok 16 data20_70 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S005.data0_10 2731 1074) (Block.part Edge16S107S005.data0_11 0 3214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S005.holds0_10 2731 1074 (by decide +kernel)) (Block.ok.part Edge16S107S005.holds0_11 0 3214 (by decide +kernel)))

theorem holds20_69 : Block.ok 16 data20_69 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S005.data0_9 2222 1582) (Block.part Edge16S107S005.data0_10 0 2731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S005.holds0_9 2222 1582 (by decide +kernel)) (Block.ok.part Edge16S107S005.holds0_10 0 2731 (by decide +kernel)))

theorem holds20_68 : Block.ok 16 data20_68 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S005.data0_8 1702 2103) (Block.part Edge16S107S005.data0_9 0 2222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S005.holds0_8 1702 2103 (by decide +kernel)) (Block.ok.part Edge16S107S005.holds0_9 0 2222 (by decide +kernel)))

theorem holds20_67 : Block.ok 16 data20_67 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S005.data0_7 1128 2676) (Block.part Edge16S107S005.data0_8 0 1702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S005.holds0_7 1128 2676 (by decide +kernel)) (Block.ok.part Edge16S107S005.holds0_8 0 1702 (by decide +kernel)))

theorem holds20_66 : Block.ok 16 data20_66 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S005.data0_6 687 3118) (Block.part Edge16S107S005.data0_7 0 1128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S005.holds0_6 687 3118 (by decide +kernel)) (Block.ok.part Edge16S107S005.holds0_7 0 1128 (by decide +kernel)))

theorem holds20_65 : Block.ok 16 data20_65 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S005.data0_5 220 3584) (Block.part Edge16S107S005.data0_6 0 687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S005.holds0_5 220 3584 (by decide +kernel)) (Block.ok.part Edge16S107S005.holds0_6 0 687 (by decide +kernel)))

theorem holds20_64 : Block.ok 16 data20_64 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S005.data0_3 3337 467) (Block.add Edge16S107S005.data0_4 (Block.part Edge16S107S005.data0_5 0 220)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S005.holds0_3 3337 467 (by decide +kernel)) (Block.ok.add Edge16S107S005.holds0_4 (Block.ok.part Edge16S107S005.holds0_5 0 220 (by decide +kernel))))

theorem holds20_63 : Block.ok 16 data20_63 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S005.data0_2 2780 1025) (Block.part Edge16S107S005.data0_3 0 3337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S005.holds0_2 2780 1025 (by decide +kernel)) (Block.ok.part Edge16S107S005.holds0_3 0 3337 (by decide +kernel)))

theorem holds20_62 : Block.ok 16 data20_62 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S005.data0_1 2243 1561) (Block.part Edge16S107S005.data0_2 0 2780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S005.holds0_1 2243 1561 (by decide +kernel)) (Block.ok.part Edge16S107S005.holds0_2 0 2780 (by decide +kernel)))

theorem holds20_61 : Block.ok 16 data20_61 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S005.data0_0 1875 1929) (Block.part Edge16S107S005.data0_1 0 2243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S005.holds0_0 1875 1929 (by decide +kernel)) (Block.ok.part Edge16S107S005.holds0_1 0 2243 (by decide +kernel)))

theorem holds20_60 : Block.ok 16 data20_60 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S004.data0_12 1512 2293) (Block.part Edge16S107S005.data0_0 0 1875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S004.holds0_12 1512 2293 (by decide +kernel)) (Block.ok.part Edge16S107S005.holds0_0 0 1875 (by decide +kernel)))

theorem holds20_59 : Block.ok 16 data20_59 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S004.data0_11 1239 2565) (Block.part Edge16S107S004.data0_12 0 1512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S004.holds0_11 1239 2565 (by decide +kernel)) (Block.ok.part Edge16S107S004.holds0_12 0 1512 (by decide +kernel)))

theorem holds20_58 : Block.ok 16 data20_58 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S004.data0_10 969 2836) (Block.part Edge16S107S004.data0_11 0 1239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S004.holds0_10 969 2836 (by decide +kernel)) (Block.ok.part Edge16S107S004.holds0_11 0 1239 (by decide +kernel)))

theorem holds20_57 : Block.ok 16 data20_57 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S004.data0_9 632 3172) (Block.part Edge16S107S004.data0_10 0 969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S004.holds0_9 632 3172 (by decide +kernel)) (Block.ok.part Edge16S107S004.holds0_10 0 969 (by decide +kernel)))
