module

public import PeakReview.Proofs.Edge20S014.Part00013

/-! Terminal root 20. The kernel checks every transition on 167,419 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_76 : Block.ok 20 data17_76 :=
  Block.pass (b := (Block.add (Block.part data18_75 1425 2568) (Block.part data18_76 0 1253))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_75 1425 2568 (by decide +kernel)) (Block.ok.part holds18_76 0 1253 (by decide +kernel)))

theorem holds17_75 : Block.ok 20 data17_75 :=
  Block.pass (b := (Block.add (Block.part data18_74 1577 2416) (Block.part data18_75 0 1425))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_74 1577 2416 (by decide +kernel)) (Block.ok.part holds18_75 0 1425 (by decide +kernel)))

theorem holds17_74 : Block.ok 20 data17_74 :=
  Block.pass (b := (Block.add (Block.part data18_73 1635 2359) (Block.part data18_74 0 1577))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_73 1635 2359 (by decide +kernel)) (Block.ok.part holds18_74 0 1577 (by decide +kernel)))

theorem holds17_73 : Block.ok 20 data17_73 :=
  Block.pass (b := (Block.add (Block.part data18_72 1657 2336) (Block.part data18_73 0 1635))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_72 1657 2336 (by decide +kernel)) (Block.ok.part holds18_73 0 1635 (by decide +kernel)))

theorem holds17_72 : Block.ok 20 data17_72 :=
  Block.pass (b := (Block.add (Block.part data18_71 1518 2475) (Block.part data18_72 0 1657))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_71 1518 2475 (by decide +kernel)) (Block.ok.part holds18_72 0 1657 (by decide +kernel)))

theorem holds17_71 : Block.ok 20 data17_71 :=
  Block.pass (b := (Block.add (Block.part data18_70 1444 2549) (Block.part data18_71 0 1518))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_70 1444 2549 (by decide +kernel)) (Block.ok.part holds18_71 0 1518 (by decide +kernel)))

theorem holds17_70 : Block.ok 20 data17_70 :=
  Block.pass (b := (Block.add (Block.part data18_69 1523 2470) (Block.part data18_70 0 1444))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_69 1523 2470 (by decide +kernel)) (Block.ok.part holds18_70 0 1444 (by decide +kernel)))

theorem holds17_69 : Block.ok 20 data17_69 :=
  Block.pass (b := (Block.add (Block.part data18_68 1723 2270) (Block.part data18_69 0 1523))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_68 1723 2270 (by decide +kernel)) (Block.ok.part holds18_69 0 1523 (by decide +kernel)))

theorem holds17_68 : Block.ok 20 data17_68 :=
  Block.pass (b := (Block.add (Block.part data18_67 1938 2056) (Block.part data18_68 0 1723))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_67 1938 2056 (by decide +kernel)) (Block.ok.part holds18_68 0 1723 (by decide +kernel)))

theorem holds17_67 : Block.ok 20 data17_67 :=
  Block.pass (b := (Block.add (Block.part data18_66 2134 1859) (Block.part data18_67 0 1938))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_66 2134 1859 (by decide +kernel)) (Block.ok.part holds18_67 0 1938 (by decide +kernel)))

theorem holds17_66 : Block.ok 20 data17_66 :=
  Block.pass (b := (Block.add (Block.part data18_65 2301 1692) (Block.part data18_66 0 2134))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_65 2301 1692 (by decide +kernel)) (Block.ok.part holds18_66 0 2134 (by decide +kernel)))

theorem holds17_65 : Block.ok 20 data17_65 :=
  Block.pass (b := (Block.add (Block.part data18_64 2425 1568) (Block.part data18_65 0 2301))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_64 2425 1568 (by decide +kernel)) (Block.ok.part holds18_65 0 2301 (by decide +kernel)))

theorem holds17_64 : Block.ok 20 data17_64 :=
  Block.pass (b := (Block.add (Block.part data18_63 2466 1527) (Block.part data18_64 0 2425))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_63 2466 1527 (by decide +kernel)) (Block.ok.part holds18_64 0 2425 (by decide +kernel)))

theorem holds17_63 : Block.ok 20 data17_63 :=
  Block.pass (b := (Block.add (Block.part data18_62 2428 1565) (Block.part data18_63 0 2466))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_62 2428 1565 (by decide +kernel)) (Block.ok.part holds18_63 0 2466 (by decide +kernel)))

theorem holds17_62 : Block.ok 20 data17_62 :=
  Block.pass (b := (Block.add (Block.part data18_61 2655 1339) (Block.part data18_62 0 2428))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_61 2655 1339 (by decide +kernel)) (Block.ok.part holds18_62 0 2428 (by decide +kernel)))

theorem holds17_61 : Block.ok 20 data17_61 :=
  Block.pass (b := (Block.add (Block.part data18_60 2725 1268) (Block.part data18_61 0 2655))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_60 2725 1268 (by decide +kernel)) (Block.ok.part holds18_61 0 2655 (by decide +kernel)))

theorem holds17_60 : Block.ok 20 data17_60 :=
  Block.pass (b := (Block.add (Block.part data18_59 2793 1200) (Block.part data18_60 0 2725))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_59 2793 1200 (by decide +kernel)) (Block.ok.part holds18_60 0 2725 (by decide +kernel)))

theorem holds17_59 : Block.ok 20 data17_59 :=
  Block.pass (b := (Block.add (Block.part data18_58 2854 1139) (Block.part data18_59 0 2793))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_58 2854 1139 (by decide +kernel)) (Block.ok.part holds18_59 0 2793 (by decide +kernel)))

theorem holds17_58 : Block.ok 20 data17_58 :=
  Block.pass (b := (Block.add (Block.part data18_57 2871 1122) (Block.part data18_58 0 2854))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_57 2871 1122 (by decide +kernel)) (Block.ok.part holds18_58 0 2854 (by decide +kernel)))

theorem holds17_57 : Block.ok 20 data17_57 :=
  Block.pass (b := (Block.add (Block.part data18_56 2744 1249) (Block.part data18_57 0 2871))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_56 2744 1249 (by decide +kernel)) (Block.ok.part holds18_57 0 2871 (by decide +kernel)))

theorem holds17_56 : Block.ok 20 data17_56 :=
  Block.pass (b := (Block.add (Block.part data18_55 2599 1395) (Block.part data18_56 0 2744))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_55 2599 1395 (by decide +kernel)) (Block.ok.part holds18_56 0 2744 (by decide +kernel)))

theorem holds17_55 : Block.ok 20 data17_55 :=
  Block.pass (b := (Block.add (Block.part data18_54 2326 1667) (Block.part data18_55 0 2599))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_54 2326 1667 (by decide +kernel)) (Block.ok.part holds18_55 0 2599 (by decide +kernel)))

theorem holds17_54 : Block.ok 20 data17_54 :=
  Block.pass (b := (Block.add (Block.part data18_53 2239 1754) (Block.part data18_54 0 2326))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_53 2239 1754 (by decide +kernel)) (Block.ok.part holds18_54 0 2326 (by decide +kernel)))

theorem holds17_53 : Block.ok 20 data17_53 :=
  Block.pass (b := (Block.add (Block.part data18_52 2123 1870) (Block.part data18_53 0 2239))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_52 2123 1870 (by decide +kernel)) (Block.ok.part holds18_53 0 2239 (by decide +kernel)))

theorem holds17_52 : Block.ok 20 data17_52 :=
  Block.pass (b := (Block.add (Block.part data18_51 1931 2062) (Block.part data18_52 0 2123))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_51 1931 2062 (by decide +kernel)) (Block.ok.part holds18_52 0 2123 (by decide +kernel)))

theorem holds17_51 : Block.ok 20 data17_51 :=
  Block.pass (b := (Block.add (Block.part data18_50 1827 2166) (Block.part data18_51 0 1931))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_50 1827 2166 (by decide +kernel)) (Block.ok.part holds18_51 0 1931 (by decide +kernel)))

theorem holds17_50 : Block.ok 20 data17_50 :=
  Block.pass (b := (Block.add (Block.part data18_49 1809 2185) (Block.part data18_50 0 1827))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 1809 2185 (by decide +kernel)) (Block.ok.part holds18_50 0 1827 (by decide +kernel)))

theorem holds17_49 : Block.ok 20 data17_49 :=
  Block.pass (b := (Block.add (Block.part data18_48 1839 2154) (Block.part data18_49 0 1809))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 1839 2154 (by decide +kernel)) (Block.ok.part holds18_49 0 1809 (by decide +kernel)))

theorem holds17_48 : Block.ok 20 data17_48 :=
  Block.pass (b := (Block.add (Block.part data18_47 1832 2161) (Block.part data18_48 0 1839))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_47 1832 2161 (by decide +kernel)) (Block.ok.part holds18_48 0 1839 (by decide +kernel)))

theorem holds17_47 : Block.ok 20 data17_47 :=
  Block.pass (b := (Block.add (Block.part data18_46 1696 2297) (Block.part data18_47 0 1832))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_46 1696 2297 (by decide +kernel)) (Block.ok.part holds18_47 0 1832 (by decide +kernel)))

theorem holds17_46 : Block.ok 20 data17_46 :=
  Block.pass (b := (Block.add (Block.part data18_45 1535 2458) (Block.part data18_46 0 1696))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 1535 2458 (by decide +kernel)) (Block.ok.part holds18_46 0 1696 (by decide +kernel)))

theorem holds17_45 : Block.ok 20 data17_45 :=
  Block.pass (b := (Block.add (Block.part data18_44 1369 2624) (Block.part data18_45 0 1535))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 1369 2624 (by decide +kernel)) (Block.ok.part holds18_45 0 1535 (by decide +kernel)))

theorem holds17_44 : Block.ok 20 data17_44 :=
  Block.pass (b := (Block.add (Block.part data18_43 1430 2564) (Block.part data18_44 0 1369))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 1430 2564 (by decide +kernel)) (Block.ok.part holds18_44 0 1369 (by decide +kernel)))

theorem holds17_43 : Block.ok 20 data17_43 :=
  Block.pass (b := (Block.add (Block.part data18_42 1344 2649) (Block.part data18_43 0 1430))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 1344 2649 (by decide +kernel)) (Block.ok.part holds18_43 0 1430 (by decide +kernel)))

theorem holds17_42 : Block.ok 20 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_41 1202 2791) (Block.part data18_42 0 1344))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 1202 2791 (by decide +kernel)) (Block.ok.part holds18_42 0 1344 (by decide +kernel)))

theorem holds17_41 : Block.ok 20 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_40 1057 2936) (Block.part data18_41 0 1202))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 1057 2936 (by decide +kernel)) (Block.ok.part holds18_41 0 1202 (by decide +kernel)))

theorem holds17_40 : Block.ok 20 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_39 889 3104) (Block.part data18_40 0 1057))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 889 3104 (by decide +kernel)) (Block.ok.part holds18_40 0 1057 (by decide +kernel)))

theorem holds17_39 : Block.ok 20 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_38 903 3090) (Block.part data18_39 0 889))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 903 3090 (by decide +kernel)) (Block.ok.part holds18_39 0 889 (by decide +kernel)))

theorem holds17_38 : Block.ok 20 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_37 789 3204) (Block.part data18_38 0 903))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 789 3204 (by decide +kernel)) (Block.ok.part holds18_38 0 903 (by decide +kernel)))

theorem holds17_37 : Block.ok 20 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_36 801 3193) (Block.part data18_37 0 789))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 801 3193 (by decide +kernel)) (Block.ok.part holds18_37 0 789 (by decide +kernel)))

theorem holds17_36 : Block.ok 20 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_35 863 3130) (Block.part data18_36 0 801))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 863 3130 (by decide +kernel)) (Block.ok.part holds18_36 0 801 (by decide +kernel)))

theorem holds17_35 : Block.ok 20 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_34 1048 2945) (Block.part data18_35 0 863))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 1048 2945 (by decide +kernel)) (Block.ok.part holds18_35 0 863 (by decide +kernel)))
