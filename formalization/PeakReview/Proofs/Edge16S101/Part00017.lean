module

public import PeakReview.Proofs.Edge16S101.Part00011

/-! Terminal root 16. The kernel checks every transition on 145,113 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_77 : Block.ok 16 data19_77 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S007.data0_3 3751 219) (Block.add Edge16S101S007.data0_4 (Block.part Edge16S101S007.data0_5 0 618)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S007.holds0_3 3751 219 (by decide +kernel)) (Block.ok.add Edge16S101S007.holds0_4 (Block.ok.part Edge16S101S007.holds0_5 0 618 (by decide +kernel))))

theorem holds19_76 : Block.ok 16 data19_76 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S007.data0_2 2791 1179) (Block.part Edge16S101S007.data0_3 0 3751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S007.holds0_2 2791 1179 (by decide +kernel)) (Block.ok.part Edge16S101S007.holds0_3 0 3751 (by decide +kernel)))

theorem holds19_75 : Block.ok 16 data19_75 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S007.data0_1 1702 2268) (Block.part Edge16S101S007.data0_2 0 2791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S007.holds0_1 1702 2268 (by decide +kernel)) (Block.ok.part Edge16S101S007.holds0_2 0 2791 (by decide +kernel)))

theorem holds19_74 : Block.ok 16 data19_74 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S007.data0_0 681 3289) (Block.part Edge16S101S007.data0_1 0 1702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S007.holds0_0 681 3289 (by decide +kernel)) (Block.ok.part Edge16S101S007.holds0_1 0 1702 (by decide +kernel)))

theorem holds19_73 : Block.ok 16 data19_73 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S006.data0_11 3662 308) (Block.add Edge16S101S006.data0_12 (Block.part Edge16S101S007.data0_0 0 681)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S006.holds0_11 3662 308 (by decide +kernel)) (Block.ok.add Edge16S101S006.holds0_12 (Block.ok.part Edge16S101S007.holds0_0 0 681 (by decide +kernel))))

theorem holds19_72 : Block.ok 16 data19_72 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S006.data0_10 2596 1374) (Block.part Edge16S101S006.data0_11 0 3662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S006.holds0_10 2596 1374 (by decide +kernel)) (Block.ok.part Edge16S101S006.holds0_11 0 3662 (by decide +kernel)))

theorem holds19_71 : Block.ok 16 data19_71 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S006.data0_9 1492 2478) (Block.part Edge16S101S006.data0_10 0 2596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S006.holds0_9 1492 2478 (by decide +kernel)) (Block.ok.part Edge16S101S006.holds0_10 0 2596 (by decide +kernel)))

theorem holds19_70 : Block.ok 16 data19_70 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S006.data0_8 555 3415) (Block.part Edge16S101S006.data0_9 0 1492))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S006.holds0_8 555 3415 (by decide +kernel)) (Block.ok.part Edge16S101S006.holds0_9 0 1492 (by decide +kernel)))

theorem holds19_69 : Block.ok 16 data19_69 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S006.data0_6 3553 417) (Block.add Edge16S101S006.data0_7 (Block.part Edge16S101S006.data0_8 0 555)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S006.holds0_6 3553 417 (by decide +kernel)) (Block.ok.add Edge16S101S006.holds0_7 (Block.ok.part Edge16S101S006.holds0_8 0 555 (by decide +kernel))))

theorem holds19_68 : Block.ok 16 data19_68 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S006.data0_5 2525 1445) (Block.part Edge16S101S006.data0_6 0 3553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S006.holds0_5 2525 1445 (by decide +kernel)) (Block.ok.part Edge16S101S006.holds0_6 0 3553 (by decide +kernel)))

theorem holds19_67 : Block.ok 16 data19_67 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S006.data0_4 1463 2507) (Block.part Edge16S101S006.data0_5 0 2525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S006.holds0_4 1463 2507 (by decide +kernel)) (Block.ok.part Edge16S101S006.holds0_5 0 2525 (by decide +kernel)))

theorem holds19_66 : Block.ok 16 data19_66 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S006.data0_3 500 3470) (Block.part Edge16S101S006.data0_4 0 1463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S006.holds0_3 500 3470 (by decide +kernel)) (Block.ok.part Edge16S101S006.holds0_4 0 1463 (by decide +kernel)))

theorem holds19_65 : Block.ok 16 data19_65 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S006.data0_1 3471 499) (Block.add Edge16S101S006.data0_2 (Block.part Edge16S101S006.data0_3 0 500)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S006.holds0_1 3471 499 (by decide +kernel)) (Block.ok.add Edge16S101S006.holds0_2 (Block.ok.part Edge16S101S006.holds0_3 0 500 (by decide +kernel))))

theorem holds19_64 : Block.ok 16 data19_64 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S006.data0_0 2503 1467) (Block.part Edge16S101S006.data0_1 0 3471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S006.holds0_0 2503 1467 (by decide +kernel)) (Block.ok.part Edge16S101S006.holds0_1 0 3471 (by decide +kernel)))

theorem holds19_63 : Block.ok 16 data19_63 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S005.data0_12 1547 2424) (Block.part Edge16S101S006.data0_0 0 2503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S005.holds0_12 1547 2424 (by decide +kernel)) (Block.ok.part Edge16S101S006.holds0_0 0 2503 (by decide +kernel)))

theorem holds19_62 : Block.ok 16 data19_62 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S005.data0_11 589 3381) (Block.part Edge16S101S005.data0_12 0 1547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S005.holds0_11 589 3381 (by decide +kernel)) (Block.ok.part Edge16S101S005.holds0_12 0 1547 (by decide +kernel)))

theorem holds19_61 : Block.ok 16 data19_61 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S005.data0_9 3606 364) (Block.add Edge16S101S005.data0_10 (Block.part Edge16S101S005.data0_11 0 589)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S005.holds0_9 3606 364 (by decide +kernel)) (Block.ok.add Edge16S101S005.holds0_10 (Block.ok.part Edge16S101S005.holds0_11 0 589 (by decide +kernel))))

theorem holds19_60 : Block.ok 16 data19_60 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S005.data0_8 2725 1245) (Block.part Edge16S101S005.data0_9 0 3606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S005.holds0_8 2725 1245 (by decide +kernel)) (Block.ok.part Edge16S101S005.holds0_9 0 3606 (by decide +kernel)))

theorem holds19_59 : Block.ok 16 data19_59 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S005.data0_7 1845 2125) (Block.part Edge16S101S005.data0_8 0 2725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S005.holds0_7 1845 2125 (by decide +kernel)) (Block.ok.part Edge16S101S005.holds0_8 0 2725 (by decide +kernel)))

theorem holds19_58 : Block.ok 16 data19_58 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S005.data0_6 923 3047) (Block.part Edge16S101S005.data0_7 0 1845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S005.holds0_6 923 3047 (by decide +kernel)) (Block.ok.part Edge16S101S005.holds0_7 0 1845 (by decide +kernel)))

theorem holds19_57 : Block.ok 16 data19_57 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S005.data0_4 3941 29) (Block.add Edge16S101S005.data0_5 (Block.part Edge16S101S005.data0_6 0 923)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S005.holds0_4 3941 29 (by decide +kernel)) (Block.ok.add Edge16S101S005.holds0_5 (Block.ok.part Edge16S101S005.holds0_6 0 923 (by decide +kernel))))

theorem holds19_56 : Block.ok 16 data19_56 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S005.data0_3 2921 1049) (Block.part Edge16S101S005.data0_4 0 3941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S005.holds0_3 2921 1049 (by decide +kernel)) (Block.ok.part Edge16S101S005.holds0_4 0 3941 (by decide +kernel)))

theorem holds19_55 : Block.ok 16 data19_55 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S005.data0_2 1853 2117) (Block.part Edge16S101S005.data0_3 0 2921))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S005.holds0_2 1853 2117 (by decide +kernel)) (Block.ok.part Edge16S101S005.holds0_3 0 2921 (by decide +kernel)))

theorem holds19_54 : Block.ok 16 data19_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S005.data0_1 796 3174) (Block.part Edge16S101S005.data0_2 0 1853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S005.holds0_1 796 3174 (by decide +kernel)) (Block.ok.part Edge16S101S005.holds0_2 0 1853 (by decide +kernel)))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S004.data0_12 3747 223) (Block.add Edge16S101S005.data0_0 (Block.part Edge16S101S005.data0_1 0 796)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S004.holds0_12 3747 223 (by decide +kernel)) (Block.ok.add Edge16S101S005.holds0_0 (Block.ok.part Edge16S101S005.holds0_1 0 796 (by decide +kernel))))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S004.data0_11 2752 1218) (Block.part Edge16S101S004.data0_12 0 3747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S004.holds0_11 2752 1218 (by decide +kernel)) (Block.ok.part Edge16S101S004.holds0_12 0 3747 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S004.data0_10 1723 2247) (Block.part Edge16S101S004.data0_11 0 2752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S004.holds0_10 1723 2247 (by decide +kernel)) (Block.ok.part Edge16S101S004.holds0_11 0 2752 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S004.data0_9 691 3279) (Block.part Edge16S101S004.data0_10 0 1723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S004.holds0_9 691 3279 (by decide +kernel)) (Block.ok.part Edge16S101S004.holds0_10 0 1723 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S004.data0_7 3633 337) (Block.add Edge16S101S004.data0_8 (Block.part Edge16S101S004.data0_9 0 691)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S004.holds0_7 3633 337 (by decide +kernel)) (Block.ok.add Edge16S101S004.holds0_8 (Block.ok.part Edge16S101S004.holds0_9 0 691 (by decide +kernel))))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S004.data0_6 2483 1487) (Block.part Edge16S101S004.data0_7 0 3633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S004.holds0_6 2483 1487 (by decide +kernel)) (Block.ok.part Edge16S101S004.holds0_7 0 3633 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S004.data0_5 1243 2727) (Block.part Edge16S101S004.data0_6 0 2483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S004.holds0_5 1243 2727 (by decide +kernel)) (Block.ok.part Edge16S101S004.holds0_6 0 2483 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S004.data0_4 328 3642) (Block.part Edge16S101S004.data0_5 0 1243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S004.holds0_4 328 3642 (by decide +kernel)) (Block.ok.part Edge16S101S004.holds0_5 0 1243 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S004.data0_2 3271 699) (Block.add Edge16S101S004.data0_3 (Block.part Edge16S101S004.data0_4 0 328)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S004.holds0_2 3271 699 (by decide +kernel)) (Block.ok.add Edge16S101S004.holds0_3 (Block.ok.part Edge16S101S004.holds0_4 0 328 (by decide +kernel))))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S004.data0_1 2106 1864) (Block.part Edge16S101S004.data0_2 0 3271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S004.holds0_1 2106 1864 (by decide +kernel)) (Block.ok.part Edge16S101S004.holds0_2 0 3271 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S004.data0_0 893 3077) (Block.part Edge16S101S004.data0_1 0 2106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S004.holds0_0 893 3077 (by decide +kernel)) (Block.ok.part Edge16S101S004.holds0_1 0 2106 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S003.data0_11 3676 294) (Block.add Edge16S101S003.data0_12 (Block.part Edge16S101S004.data0_0 0 893)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S003.holds0_11 3676 294 (by decide +kernel)) (Block.ok.add Edge16S101S003.holds0_12 (Block.ok.part Edge16S101S004.holds0_0 0 893 (by decide +kernel))))
