module

public import PeakReview.Proofs.Press12.Part00162

/-! Terminal root 12. The kernel checks every transition on 147,132 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds33_86 : Block.ok 12 data33_86 :=
  Block.pass (b := (Block.add (Block.part data34_97 264 3819) (Block.part data34_98 0 781))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_97 264 3819 (by decide +kernel)) (Block.ok.part holds34_98 0 781 (by decide +kernel)))

theorem holds33_85 : Block.ok 12 data33_85 :=
  Block.pass (b := (Block.add (Block.part data34_95 3719 364) (Block.add data34_96 (Block.part data34_97 0 264)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_95 3719 364 (by decide +kernel)) (Block.ok.add holds34_96 (Block.ok.part holds34_97 0 264 (by decide +kernel))))

theorem holds33_84 : Block.ok 12 data33_84 :=
  Block.pass (b := (Block.add (Block.part data34_94 3171 911) (Block.part data34_95 0 3719))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_94 3171 911 (by decide +kernel)) (Block.ok.part holds34_95 0 3719 (by decide +kernel)))

theorem holds33_83 : Block.ok 12 data33_83 :=
  Block.pass (b := (Block.add (Block.part data34_93 2676 1407) (Block.part data34_94 0 3171))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_93 2676 1407 (by decide +kernel)) (Block.ok.part holds34_94 0 3171 (by decide +kernel)))

theorem holds33_82 : Block.ok 12 data33_82 :=
  Block.pass (b := (Block.add (Block.part data34_92 2280 1802) (Block.part data34_93 0 2676))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_92 2280 1802 (by decide +kernel)) (Block.ok.part holds34_93 0 2676 (by decide +kernel)))

theorem holds33_81 : Block.ok 12 data33_81 :=
  Block.pass (b := (Block.add (Block.part data34_91 1772 2311) (Block.part data34_92 0 2280))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_91 1772 2311 (by decide +kernel)) (Block.ok.part holds34_92 0 2280 (by decide +kernel)))

theorem holds33_80 : Block.ok 12 data33_80 :=
  Block.pass (b := (Block.add (Block.part data34_90 1264 2818) (Block.part data34_91 0 1772))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_90 1264 2818 (by decide +kernel)) (Block.ok.part holds34_91 0 1772 (by decide +kernel)))

theorem holds33_79 : Block.ok 12 data33_79 :=
  Block.pass (b := (Block.add (Block.part data34_89 598 3485) (Block.part data34_90 0 1264))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_89 598 3485 (by decide +kernel)) (Block.ok.part holds34_90 0 1264 (by decide +kernel)))

theorem holds33_78 : Block.ok 12 data33_78 :=
  Block.pass (b := (Block.add (Block.part data34_88 48 4034) (Block.part data34_89 0 598))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_88 48 4034 (by decide +kernel)) (Block.ok.part holds34_89 0 598 (by decide +kernel)))

theorem holds33_77 : Block.ok 12 data33_77 :=
  Block.pass (b := (Block.add (Block.part data34_86 3597 485) (Block.add data34_87 (Block.part data34_88 0 48)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_86 3597 485 (by decide +kernel)) (Block.ok.add holds34_87 (Block.ok.part holds34_88 0 48 (by decide +kernel))))

theorem holds33_76 : Block.ok 12 data33_76 :=
  Block.pass (b := (Block.add (Block.part data34_85 3045 1038) (Block.part data34_86 0 3597))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_85 3045 1038 (by decide +kernel)) (Block.ok.part holds34_86 0 3597 (by decide +kernel)))

theorem holds33_75 : Block.ok 12 data33_75 :=
  Block.pass (b := (Block.add (Block.part data34_84 2416 1666) (Block.part data34_85 0 3045))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_84 2416 1666 (by decide +kernel)) (Block.ok.part holds34_85 0 3045 (by decide +kernel)))

theorem holds33_74 : Block.ok 12 data33_74 :=
  Block.pass (b := (Block.add (Block.part data34_83 1707 2376) (Block.part data34_84 0 2416))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_83 1707 2376 (by decide +kernel)) (Block.ok.part holds34_84 0 2416 (by decide +kernel)))

theorem holds33_73 : Block.ok 12 data33_73 :=
  Block.pass (b := (Block.add (Block.part data34_82 1056 3026) (Block.part data34_83 0 1707))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_82 1056 3026 (by decide +kernel)) (Block.ok.part holds34_83 0 1707 (by decide +kernel)))

theorem holds33_72 : Block.ok 12 data33_72 :=
  Block.pass (b := (Block.add (Block.part data34_81 432 3651) (Block.part data34_82 0 1056))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_81 432 3651 (by decide +kernel)) (Block.ok.part holds34_82 0 1056 (by decide +kernel)))

theorem holds33_71 : Block.ok 12 data33_71 :=
  Block.pass (b := (Block.add (Block.part data34_79 3828 255) (Block.add data34_80 (Block.part data34_81 0 432)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_79 3828 255 (by decide +kernel)) (Block.ok.add holds34_80 (Block.ok.part holds34_81 0 432 (by decide +kernel))))

theorem holds33_70 : Block.ok 12 data33_70 :=
  Block.pass (b := (Block.add (Block.part data34_78 3310 772) (Block.part data34_79 0 3828))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_78 3310 772 (by decide +kernel)) (Block.ok.part holds34_79 0 3828 (by decide +kernel)))

theorem holds33_69 : Block.ok 12 data33_69 :=
  Block.pass (b := (Block.add (Block.part data34_77 2906 1177) (Block.part data34_78 0 3310))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_77 2906 1177 (by decide +kernel)) (Block.ok.part holds34_78 0 3310 (by decide +kernel)))

theorem holds33_68 : Block.ok 12 data33_68 :=
  Block.pass (b := (Block.add (Block.part data34_76 2445 1637) (Block.part data34_77 0 2906))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_76 2445 1637 (by decide +kernel)) (Block.ok.part holds34_77 0 2906 (by decide +kernel)))

theorem holds33_67 : Block.ok 12 data33_67 :=
  Block.pass (b := (Block.add (Block.part data34_75 1834 2249) (Block.part data34_76 0 2445))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_75 1834 2249 (by decide +kernel)) (Block.ok.part holds34_76 0 2445 (by decide +kernel)))

theorem holds33_66 : Block.ok 12 data33_66 :=
  Block.pass (b := (Block.add (Block.part data34_74 1207 2875) (Block.part data34_75 0 1834))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_74 1207 2875 (by decide +kernel)) (Block.ok.part holds34_75 0 1834 (by decide +kernel)))

theorem holds33_65 : Block.ok 12 data33_65 :=
  Block.pass (b := (Block.add (Block.part data34_73 456 3627) (Block.part data34_74 0 1207))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_73 456 3627 (by decide +kernel)) (Block.ok.part holds34_74 0 1207 (by decide +kernel)))

theorem holds33_64 : Block.ok 12 data33_64 :=
  Block.pass (b := (Block.add (Block.part data34_71 3830 253) (Block.add data34_72 (Block.part data34_73 0 456)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_71 3830 253 (by decide +kernel)) (Block.ok.add holds34_72 (Block.ok.part holds34_73 0 456 (by decide +kernel))))

theorem holds33_63 : Block.ok 12 data33_63 :=
  Block.pass (b := (Block.add (Block.part data34_70 3330 752) (Block.part data34_71 0 3830))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_70 3330 752 (by decide +kernel)) (Block.ok.part holds34_71 0 3830 (by decide +kernel)))

theorem holds33_62 : Block.ok 12 data33_62 :=
  Block.pass (b := (Block.add (Block.part data34_69 2931 1152) (Block.part data34_70 0 3330))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_69 2931 1152 (by decide +kernel)) (Block.ok.part holds34_70 0 3330 (by decide +kernel)))

theorem holds33_61 : Block.ok 12 data33_61 :=
  Block.pass (b := (Block.add (Block.part data34_68 2605 1477) (Block.part data34_69 0 2931))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_68 2605 1477 (by decide +kernel)) (Block.ok.part holds34_69 0 2931 (by decide +kernel)))

theorem holds33_60 : Block.ok 12 data33_60 :=
  Block.pass (b := (Block.add (Block.part data34_67 2185 1898) (Block.part data34_68 0 2605))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_67 2185 1898 (by decide +kernel)) (Block.ok.part holds34_68 0 2605 (by decide +kernel)))

theorem holds33_59 : Block.ok 12 data33_59 :=
  Block.pass (b := (Block.add (Block.part data34_66 1712 2370) (Block.part data34_67 0 2185))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_66 1712 2370 (by decide +kernel)) (Block.ok.part holds34_67 0 2185 (by decide +kernel)))

theorem holds33_58 : Block.ok 12 data33_58 :=
  Block.pass (b := (Block.add (Block.part data34_65 1246 2837) (Block.part data34_66 0 1712))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_65 1246 2837 (by decide +kernel)) (Block.ok.part holds34_66 0 1712 (by decide +kernel)))

theorem holds33_57 : Block.ok 12 data33_57 :=
  Block.pass (b := (Block.add (Block.part data34_64 726 3356) (Block.part data34_65 0 1246))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_64 726 3356 (by decide +kernel)) (Block.ok.part holds34_65 0 1246 (by decide +kernel)))

theorem holds33_56 : Block.ok 12 data33_56 :=
  Block.pass (b := (Block.add (Block.part data34_63 282 3801) (Block.part data34_64 0 726))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_63 282 3801 (by decide +kernel)) (Block.ok.part holds34_64 0 726 (by decide +kernel)))

theorem holds33_55 : Block.ok 12 data33_55 :=
  Block.pass (b := (Block.add (Block.part data34_61 3906 177) (Block.add data34_62 (Block.part data34_63 0 282)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_61 3906 177 (by decide +kernel)) (Block.ok.add holds34_62 (Block.ok.part holds34_63 0 282 (by decide +kernel))))

theorem holds33_54 : Block.ok 12 data33_54 :=
  Block.pass (b := (Block.add (Block.part data34_60 3438 644) (Block.part data34_61 0 3906))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_60 3438 644 (by decide +kernel)) (Block.ok.part holds34_61 0 3906 (by decide +kernel)))

theorem holds33_53 : Block.ok 12 data33_53 :=
  Block.pass (b := (Block.add (Block.part data34_59 2909 1174) (Block.part data34_60 0 3438))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_59 2909 1174 (by decide +kernel)) (Block.ok.part holds34_60 0 3438 (by decide +kernel)))

theorem holds33_52 : Block.ok 12 data33_52 :=
  Block.pass (b := (Block.add (Block.part data34_58 2299 1783) (Block.part data34_59 0 2909))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_58 2299 1783 (by decide +kernel)) (Block.ok.part holds34_59 0 2909 (by decide +kernel)))

theorem holds33_51 : Block.ok 12 data33_51 :=
  Block.pass (b := (Block.add (Block.part data34_57 1764 2319) (Block.part data34_58 0 2299))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_57 1764 2319 (by decide +kernel)) (Block.ok.part holds34_58 0 2299 (by decide +kernel)))
