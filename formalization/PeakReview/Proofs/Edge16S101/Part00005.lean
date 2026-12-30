module

public import PeakReview.Proofs.Edge16S101S000.Part00022
public import PeakReview.Proofs.Edge16S101S001.Part00022
public import PeakReview.Proofs.Edge16S101S002.Part00028
public import PeakReview.Proofs.Edge16S101S003.Part00029
public import PeakReview.Proofs.Edge16S101S004.Part00033
public import PeakReview.Proofs.Edge16S101S005.Part00034
public import PeakReview.Proofs.Edge16S101S006.Part00041
public import PeakReview.Proofs.Edge16S101S007.Part00047
public import PeakReview.Proofs.Edge16S101S008.Part00052
public import PeakReview.Proofs.Edge16S101S009.Part00038
public import PeakReview.Proofs.Edge16S101S010.Part00036
public import PeakReview.Proofs.Edge16S101S011.Part00038
public import PeakReview.Proofs.Edge16S101S012.Part00039
public import PeakReview.Proofs.Edge16S101S013.Part00053
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S101.Data

/-! Terminal root 16. The kernel checks every transition on 145,114 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds19_149 : Block.ok 16 data19_149 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S013.data0_11 3656 314) Edge16S101S013.data0_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S013.holds0_11 3656 314 (by decide +kernel)) Edge16S101S013.holds0_12)

theorem holds19_148 : Block.ok 16 data19_148 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S013.data0_10 3375 595) (Block.part Edge16S101S013.data0_11 0 3656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S013.holds0_10 3375 595 (by decide +kernel)) (Block.ok.part Edge16S101S013.holds0_11 0 3656 (by decide +kernel)))

theorem holds19_147 : Block.ok 16 data19_147 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S013.data0_9 2987 983) (Block.part Edge16S101S013.data0_10 0 3375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S013.holds0_9 2987 983 (by decide +kernel)) (Block.ok.part Edge16S101S013.holds0_10 0 3375 (by decide +kernel)))

theorem holds19_146 : Block.ok 16 data19_146 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S013.data0_8 2576 1394) (Block.part Edge16S101S013.data0_9 0 2987))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S013.holds0_8 2576 1394 (by decide +kernel)) (Block.ok.part Edge16S101S013.holds0_9 0 2987 (by decide +kernel)))

theorem holds19_145 : Block.ok 16 data19_145 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S013.data0_7 2092 1878) (Block.part Edge16S101S013.data0_8 0 2576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S013.holds0_7 2092 1878 (by decide +kernel)) (Block.ok.part Edge16S101S013.holds0_8 0 2576 (by decide +kernel)))

theorem holds19_144 : Block.ok 16 data19_144 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S013.data0_6 1635 2335) (Block.part Edge16S101S013.data0_7 0 2092))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S013.holds0_6 1635 2335 (by decide +kernel)) (Block.ok.part Edge16S101S013.holds0_7 0 2092 (by decide +kernel)))

theorem holds19_143 : Block.ok 16 data19_143 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S013.data0_5 982 2988) (Block.part Edge16S101S013.data0_6 0 1635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S013.holds0_5 982 2988 (by decide +kernel)) (Block.ok.part Edge16S101S013.holds0_6 0 1635 (by decide +kernel)))

theorem holds19_142 : Block.ok 16 data19_142 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S013.data0_4 176 3794) (Block.part Edge16S101S013.data0_5 0 982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S013.holds0_4 176 3794 (by decide +kernel)) (Block.ok.part Edge16S101S013.holds0_5 0 982 (by decide +kernel)))

theorem holds19_141 : Block.ok 16 data19_141 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S013.data0_2 3280 690) (Block.add Edge16S101S013.data0_3 (Block.part Edge16S101S013.data0_4 0 176)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S013.holds0_2 3280 690 (by decide +kernel)) (Block.ok.add Edge16S101S013.holds0_3 (Block.ok.part Edge16S101S013.holds0_4 0 176 (by decide +kernel))))

theorem holds19_140 : Block.ok 16 data19_140 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S013.data0_1 2630 1340) (Block.part Edge16S101S013.data0_2 0 3280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S013.holds0_1 2630 1340 (by decide +kernel)) (Block.ok.part Edge16S101S013.holds0_2 0 3280 (by decide +kernel)))

theorem holds19_139 : Block.ok 16 data19_139 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S013.data0_0 2067 1903) (Block.part Edge16S101S013.data0_1 0 2630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S013.holds0_0 2067 1903 (by decide +kernel)) (Block.ok.part Edge16S101S013.holds0_1 0 2630 (by decide +kernel)))

theorem holds19_138 : Block.ok 16 data19_138 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S012.data0_12 1407 2564) (Block.part Edge16S101S013.data0_0 0 2067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S012.holds0_12 1407 2564 (by decide +kernel)) (Block.ok.part Edge16S101S013.holds0_0 0 2067 (by decide +kernel)))

theorem holds19_137 : Block.ok 16 data19_137 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S012.data0_11 810 3160) (Block.part Edge16S101S012.data0_12 0 1407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S012.holds0_11 810 3160 (by decide +kernel)) (Block.ok.part Edge16S101S012.holds0_12 0 1407 (by decide +kernel)))

theorem holds19_136 : Block.ok 16 data19_136 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S012.data0_10 148 3822) (Block.part Edge16S101S012.data0_11 0 810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S012.holds0_10 148 3822 (by decide +kernel)) (Block.ok.part Edge16S101S012.holds0_11 0 810 (by decide +kernel)))

theorem holds19_135 : Block.ok 16 data19_135 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S012.data0_8 3385 585) (Block.add Edge16S101S012.data0_9 (Block.part Edge16S101S012.data0_10 0 148)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S012.holds0_8 3385 585 (by decide +kernel)) (Block.ok.add Edge16S101S012.holds0_9 (Block.ok.part Edge16S101S012.holds0_10 0 148 (by decide +kernel))))

theorem holds19_134 : Block.ok 16 data19_134 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S012.data0_7 2620 1350) (Block.part Edge16S101S012.data0_8 0 3385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S012.holds0_7 2620 1350 (by decide +kernel)) (Block.ok.part Edge16S101S012.holds0_8 0 3385 (by decide +kernel)))

theorem holds19_133 : Block.ok 16 data19_133 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S012.data0_6 1819 2151) (Block.part Edge16S101S012.data0_7 0 2620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S012.holds0_6 1819 2151 (by decide +kernel)) (Block.ok.part Edge16S101S012.holds0_7 0 2620 (by decide +kernel)))

theorem holds19_132 : Block.ok 16 data19_132 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S012.data0_5 1033 2937) (Block.part Edge16S101S012.data0_6 0 1819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S012.holds0_5 1033 2937 (by decide +kernel)) (Block.ok.part Edge16S101S012.holds0_6 0 1819 (by decide +kernel)))

theorem holds19_131 : Block.ok 16 data19_131 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S012.data0_4 207 3763) (Block.part Edge16S101S012.data0_5 0 1033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S012.holds0_4 207 3763 (by decide +kernel)) (Block.ok.part Edge16S101S012.holds0_5 0 1033 (by decide +kernel)))

theorem holds19_130 : Block.ok 16 data19_130 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S012.data0_2 3371 599) (Block.add Edge16S101S012.data0_3 (Block.part Edge16S101S012.data0_4 0 207)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S012.holds0_2 3371 599 (by decide +kernel)) (Block.ok.add Edge16S101S012.holds0_3 (Block.ok.part Edge16S101S012.holds0_4 0 207 (by decide +kernel))))

theorem holds19_129 : Block.ok 16 data19_129 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S012.data0_1 2454 1516) (Block.part Edge16S101S012.data0_2 0 3371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S012.holds0_1 2454 1516 (by decide +kernel)) (Block.ok.part Edge16S101S012.holds0_2 0 3371 (by decide +kernel)))

theorem holds19_128 : Block.ok 16 data19_128 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S012.data0_0 1528 2442) (Block.part Edge16S101S012.data0_1 0 2454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S012.holds0_0 1528 2442 (by decide +kernel)) (Block.ok.part Edge16S101S012.holds0_1 0 2454 (by decide +kernel)))

theorem holds19_127 : Block.ok 16 data19_127 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S011.data0_12 628 3342) (Block.part Edge16S101S012.data0_0 0 1528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S011.holds0_12 628 3342 (by decide +kernel)) (Block.ok.part Edge16S101S012.holds0_0 0 1528 (by decide +kernel)))

theorem holds19_126 : Block.ok 16 data19_126 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S011.data0_10 3685 285) (Block.add Edge16S101S011.data0_11 (Block.part Edge16S101S011.data0_12 0 628)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S011.holds0_10 3685 285 (by decide +kernel)) (Block.ok.add Edge16S101S011.holds0_11 (Block.ok.part Edge16S101S011.holds0_12 0 628 (by decide +kernel))))

theorem holds19_125 : Block.ok 16 data19_125 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S011.data0_9 2808 1162) (Block.part Edge16S101S011.data0_10 0 3685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S011.holds0_9 2808 1162 (by decide +kernel)) (Block.ok.part Edge16S101S011.holds0_10 0 3685 (by decide +kernel)))

theorem holds19_124 : Block.ok 16 data19_124 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S011.data0_8 1821 2149) (Block.part Edge16S101S011.data0_9 0 2808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S011.holds0_8 1821 2149 (by decide +kernel)) (Block.ok.part Edge16S101S011.holds0_9 0 2808 (by decide +kernel)))

theorem holds19_123 : Block.ok 16 data19_123 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S011.data0_7 915 3055) (Block.part Edge16S101S011.data0_8 0 1821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S011.holds0_7 915 3055 (by decide +kernel)) (Block.ok.part Edge16S101S011.holds0_8 0 1821 (by decide +kernel)))

theorem holds19_122 : Block.ok 16 data19_122 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S011.data0_6 7 3963) (Block.part Edge16S101S011.data0_7 0 915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S011.holds0_6 7 3963 (by decide +kernel)) (Block.ok.part Edge16S101S011.holds0_7 0 915 (by decide +kernel)))

theorem holds19_121 : Block.ok 16 data19_121 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S011.data0_4 3108 862) (Block.add Edge16S101S011.data0_5 (Block.part Edge16S101S011.data0_6 0 7)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S011.holds0_4 3108 862 (by decide +kernel)) (Block.ok.add Edge16S101S011.holds0_5 (Block.ok.part Edge16S101S011.holds0_6 0 7 (by decide +kernel))))

theorem holds19_120 : Block.ok 16 data19_120 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S011.data0_3 2298 1672) (Block.part Edge16S101S011.data0_4 0 3108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S011.holds0_3 2298 1672 (by decide +kernel)) (Block.ok.part Edge16S101S011.holds0_4 0 3108 (by decide +kernel)))

theorem holds19_119 : Block.ok 16 data19_119 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S011.data0_2 1338 2632) (Block.part Edge16S101S011.data0_3 0 2298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S011.holds0_2 1338 2632 (by decide +kernel)) (Block.ok.part Edge16S101S011.holds0_3 0 2298 (by decide +kernel)))

theorem holds19_118 : Block.ok 16 data19_118 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S011.data0_1 374 3596) (Block.part Edge16S101S011.data0_2 0 1338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S011.holds0_1 374 3596 (by decide +kernel)) (Block.ok.part Edge16S101S011.holds0_2 0 1338 (by decide +kernel)))

theorem holds19_117 : Block.ok 16 data19_117 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S010.data0_12 3344 627) (Block.add Edge16S101S011.data0_0 (Block.part Edge16S101S011.data0_1 0 374)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S010.holds0_12 3344 627 (by decide +kernel)) (Block.ok.add Edge16S101S011.holds0_0 (Block.ok.part Edge16S101S011.holds0_1 0 374 (by decide +kernel))))

theorem holds19_116 : Block.ok 16 data19_116 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S010.data0_11 2412 1558) (Block.part Edge16S101S010.data0_12 0 3344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S010.holds0_11 2412 1558 (by decide +kernel)) (Block.ok.part Edge16S101S010.holds0_12 0 3344 (by decide +kernel)))

theorem holds19_115 : Block.ok 16 data19_115 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S010.data0_10 1536 2434) (Block.part Edge16S101S010.data0_11 0 2412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S010.holds0_10 1536 2434 (by decide +kernel)) (Block.ok.part Edge16S101S010.holds0_11 0 2412 (by decide +kernel)))

theorem holds19_114 : Block.ok 16 data19_114 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S010.data0_9 752 3218) (Block.part Edge16S101S010.data0_10 0 1536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S010.holds0_9 752 3218 (by decide +kernel)) (Block.ok.part Edge16S101S010.holds0_10 0 1536 (by decide +kernel)))
