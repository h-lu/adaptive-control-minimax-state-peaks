module

public import PeakReview.Proofs.Edge16S075.Part00027

/-! Terminal root 16. The kernel checks every transition on 168,013 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_14 2158 1819) (Block.part data22_15 0 1751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 2158 1819 (by decide +kernel)) (Block.ok.part holds22_15 0 1751 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_13 2520 1458) (Block.part data22_14 0 2158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 2520 1458 (by decide +kernel)) (Block.ok.part holds22_14 0 2158 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_12 2917 1060) (Block.part data22_13 0 2520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 2917 1060 (by decide +kernel)) (Block.ok.part holds22_13 0 2520 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_11 3390 588) (Block.part data22_12 0 2917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 3390 588 (by decide +kernel)) (Block.ok.part holds22_12 0 2917 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_10 3744 233) (Block.part data22_11 0 3390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 3744 233 (by decide +kernel)) (Block.ok.part holds22_11 0 3390 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.part data22_10 47 3697)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_10 47 3697 (by decide +kernel))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_9 308 3669) (Block.part data22_10 0 47))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 308 3669 (by decide +kernel)) (Block.ok.part holds22_10 0 47 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_8 568 3410) (Block.part data22_9 0 308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 568 3410 (by decide +kernel)) (Block.ok.part holds22_9 0 308 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_7 765 3212) (Block.part data22_8 0 568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 765 3212 (by decide +kernel)) (Block.ok.part holds22_8 0 568 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 1019 2959) (Block.part data22_7 0 765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1019 2959 (by decide +kernel)) (Block.ok.part holds22_7 0 765 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 1303 2674) (Block.part data22_6 0 1019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1303 2674 (by decide +kernel)) (Block.ok.part holds22_6 0 1019 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 1778 2200) (Block.part data22_5 0 1303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1778 2200 (by decide +kernel)) (Block.ok.part holds22_5 0 1303 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 2313 1664) (Block.part data22_4 0 1778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2313 1664 (by decide +kernel)) (Block.ok.part holds22_4 0 1778 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 2671 1307) (Block.part data22_3 0 2313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2671 1307 (by decide +kernel)) (Block.ok.part holds22_3 0 2313 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 3158 819) (Block.part data22_2 0 2671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3158 819 (by decide +kernel)) (Block.ok.part holds22_2 0 2671 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3680 297) (Block.part data22_1 0 3158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3680 297 (by decide +kernel)) (Block.ok.part holds22_1 0 3158 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3680)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3680 (by decide +kernel))

theorem holds20_69 : Block.ok 16 data20_69 :=
  Block.pass (b := (Block.part data21_65 435 3563)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_65 435 3563 (by decide +kernel))

theorem holds20_68 : Block.ok 16 data20_68 :=
  Block.pass (b := (Block.add (Block.part data21_64 639 3358) (Block.part data21_65 0 435))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_64 639 3358 (by decide +kernel)) (Block.ok.part holds21_65 0 435 (by decide +kernel)))

theorem holds20_67 : Block.ok 16 data20_67 :=
  Block.pass (b := (Block.add (Block.part data21_63 648 3349) (Block.part data21_64 0 639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_63 648 3349 (by decide +kernel)) (Block.ok.part holds21_64 0 639 (by decide +kernel)))

theorem holds20_66 : Block.ok 16 data20_66 :=
  Block.pass (b := (Block.add (Block.part data21_62 585 3412) (Block.part data21_63 0 648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_62 585 3412 (by decide +kernel)) (Block.ok.part holds21_63 0 648 (by decide +kernel)))

theorem holds20_65 : Block.ok 16 data20_65 :=
  Block.pass (b := (Block.add (Block.part data21_61 752 3245) (Block.part data21_62 0 585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_61 752 3245 (by decide +kernel)) (Block.ok.part holds21_62 0 585 (by decide +kernel)))

theorem holds20_64 : Block.ok 16 data20_64 :=
  Block.pass (b := (Block.add (Block.part data21_60 1015 2982) (Block.part data21_61 0 752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_60 1015 2982 (by decide +kernel)) (Block.ok.part holds21_61 0 752 (by decide +kernel)))

theorem holds20_63 : Block.ok 16 data20_63 :=
  Block.pass (b := (Block.add (Block.part data21_59 1144 2854) (Block.part data21_60 0 1015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_59 1144 2854 (by decide +kernel)) (Block.ok.part holds21_60 0 1015 (by decide +kernel)))

theorem holds20_62 : Block.ok 16 data20_62 :=
  Block.pass (b := (Block.add (Block.part data21_58 1234 2763) (Block.part data21_59 0 1144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_58 1234 2763 (by decide +kernel)) (Block.ok.part holds21_59 0 1144 (by decide +kernel)))

theorem holds20_61 : Block.ok 16 data20_61 :=
  Block.pass (b := (Block.add (Block.part data21_57 1284 2713) (Block.part data21_58 0 1234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_57 1284 2713 (by decide +kernel)) (Block.ok.part holds21_58 0 1234 (by decide +kernel)))

theorem holds20_60 : Block.ok 16 data20_60 :=
  Block.pass (b := (Block.add (Block.part data21_56 1276 2721) (Block.part data21_57 0 1284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_56 1276 2721 (by decide +kernel)) (Block.ok.part holds21_57 0 1284 (by decide +kernel)))

theorem holds20_59 : Block.ok 16 data20_59 :=
  Block.pass (b := (Block.add (Block.part data21_55 1305 2692) (Block.part data21_56 0 1276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_55 1305 2692 (by decide +kernel)) (Block.ok.part holds21_56 0 1276 (by decide +kernel)))

theorem holds20_58 : Block.ok 16 data20_58 :=
  Block.pass (b := (Block.add (Block.part data21_54 1329 2668) (Block.part data21_55 0 1305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_54 1329 2668 (by decide +kernel)) (Block.ok.part holds21_55 0 1305 (by decide +kernel)))

theorem holds20_57 : Block.ok 16 data20_57 :=
  Block.pass (b := (Block.add (Block.part data21_53 1420 2577) (Block.part data21_54 0 1329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_53 1420 2577 (by decide +kernel)) (Block.ok.part holds21_54 0 1329 (by decide +kernel)))

theorem holds20_56 : Block.ok 16 data20_56 :=
  Block.pass (b := (Block.add (Block.part data21_52 1479 2519) (Block.part data21_53 0 1420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_52 1479 2519 (by decide +kernel)) (Block.ok.part holds21_53 0 1420 (by decide +kernel)))

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.add (Block.part data21_51 1740 2257) (Block.part data21_52 0 1479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_51 1740 2257 (by decide +kernel)) (Block.ok.part holds21_52 0 1479 (by decide +kernel)))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part data21_50 1961 2036) (Block.part data21_51 0 1740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_50 1961 2036 (by decide +kernel)) (Block.ok.part holds21_51 0 1740 (by decide +kernel)))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part data21_49 2056 1941) (Block.part data21_50 0 1961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_49 2056 1941 (by decide +kernel)) (Block.ok.part holds21_50 0 1961 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.add (Block.part data21_48 2121 1876) (Block.part data21_49 0 2056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_48 2121 1876 (by decide +kernel)) (Block.ok.part holds21_49 0 2056 (by decide +kernel)))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_47 2132 1865) (Block.part data21_48 0 2121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 2132 1865 (by decide +kernel)) (Block.ok.part holds21_48 0 2121 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_46 2404 1594) (Block.part data21_47 0 2132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 2404 1594 (by decide +kernel)) (Block.ok.part holds21_47 0 2132 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_45 2599 1398) (Block.part data21_46 0 2404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 2599 1398 (by decide +kernel)) (Block.ok.part holds21_46 0 2404 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part data21_44 2751 1246) (Block.part data21_45 0 2599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 2751 1246 (by decide +kernel)) (Block.ok.part holds21_45 0 2599 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_43 2916 1081) (Block.part data21_44 0 2751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 2916 1081 (by decide +kernel)) (Block.ok.part holds21_44 0 2751 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_42 3086 911) (Block.part data21_43 0 2916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 3086 911 (by decide +kernel)) (Block.ok.part holds21_43 0 2916 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_41 3288 709) (Block.part data21_42 0 3086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 3288 709 (by decide +kernel)) (Block.ok.part holds21_42 0 3086 (by decide +kernel)))
