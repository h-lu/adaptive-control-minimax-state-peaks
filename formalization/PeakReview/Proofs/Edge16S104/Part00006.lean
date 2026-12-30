module

public import PeakReview.Proofs.Edge16S104S000.Part00011
public import PeakReview.Proofs.Edge16S104S001.Part00012
public import PeakReview.Proofs.Edge16S104S002.Part00014
public import PeakReview.Proofs.Edge16S104S003.Part00018
public import PeakReview.Proofs.Edge16S104S004.Part00023
public import PeakReview.Proofs.Edge16S104S005.Part00029
public import PeakReview.Proofs.Edge16S104S006.Part00031
public import PeakReview.Proofs.Edge16S104S007.Part00032
public import PeakReview.Proofs.Edge16S104S008.Part00037
public import PeakReview.Proofs.Edge16S104S009.Part00035
public import PeakReview.Proofs.Edge16S104S010.Part00040
public import PeakReview.Proofs.Edge16S104S011.Part00044
public import PeakReview.Proofs.Edge16S104S012.Part00042
public import PeakReview.Proofs.Edge16S104S013.Part00038
public import PeakReview.Proofs.Edge16S104S014.Part00034
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S104.Data

/-! Terminal root 16. The kernel checks every transition on 168,701 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds19_147 : Block.ok 16 data19_147 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S014.data0_11 2528 1213) Edge16S104S014.data0_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S014.holds0_11 2528 1213 (by decide +kernel)) Edge16S104S014.holds0_12)

theorem holds19_146 : Block.ok 16 data19_146 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S014.data0_10 1300 2441) (Block.part Edge16S104S014.data0_11 0 2528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S014.holds0_10 1300 2441 (by decide +kernel)) (Block.ok.part Edge16S104S014.holds0_11 0 2528 (by decide +kernel)))

theorem holds19_145 : Block.ok 16 data19_145 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S014.data0_9 64 3677) (Block.part Edge16S104S014.data0_10 0 1300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S014.holds0_9 64 3677 (by decide +kernel)) (Block.ok.part Edge16S104S014.holds0_10 0 1300 (by decide +kernel)))

theorem holds19_144 : Block.ok 16 data19_144 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S014.data0_7 2492 1249) (Block.add Edge16S104S014.data0_8 (Block.part Edge16S104S014.data0_9 0 64)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S014.holds0_7 2492 1249 (by decide +kernel)) (Block.ok.add Edge16S104S014.holds0_8 (Block.ok.part Edge16S104S014.holds0_9 0 64 (by decide +kernel))))

theorem holds19_143 : Block.ok 16 data19_143 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S014.data0_6 1077 2664) (Block.part Edge16S104S014.data0_7 0 2492))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S014.holds0_6 1077 2664 (by decide +kernel)) (Block.ok.part Edge16S104S014.holds0_7 0 2492 (by decide +kernel)))

theorem holds19_142 : Block.ok 16 data19_142 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S014.data0_4 3382 360) (Block.add Edge16S104S014.data0_5 (Block.part Edge16S104S014.data0_6 0 1077)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S014.holds0_4 3382 360 (by decide +kernel)) (Block.ok.add Edge16S104S014.holds0_5 (Block.ok.part Edge16S104S014.holds0_6 0 1077 (by decide +kernel))))

theorem holds19_141 : Block.ok 16 data19_141 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S014.data0_3 2089 1652) (Block.part Edge16S104S014.data0_4 0 3382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S014.holds0_3 2089 1652 (by decide +kernel)) (Block.ok.part Edge16S104S014.holds0_4 0 3382 (by decide +kernel)))

theorem holds19_140 : Block.ok 16 data19_140 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S014.data0_2 790 2951) (Block.part Edge16S104S014.data0_3 0 2089))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S014.holds0_2 790 2951 (by decide +kernel)) (Block.ok.part Edge16S104S014.holds0_3 0 2089 (by decide +kernel)))

theorem holds19_139 : Block.ok 16 data19_139 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S014.data0_0 3130 611) (Block.add Edge16S104S014.data0_1 (Block.part Edge16S104S014.data0_2 0 790)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S014.holds0_0 3130 611 (by decide +kernel)) (Block.ok.add Edge16S104S014.holds0_1 (Block.ok.part Edge16S104S014.holds0_2 0 790 (by decide +kernel))))

theorem holds19_138 : Block.ok 16 data19_138 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S013.data0_12 1758 1984) (Block.part Edge16S104S014.data0_0 0 3130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S013.holds0_12 1758 1984 (by decide +kernel)) (Block.ok.part Edge16S104S014.holds0_0 0 3130 (by decide +kernel)))

theorem holds19_137 : Block.ok 16 data19_137 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S013.data0_11 347 3394) (Block.part Edge16S104S013.data0_12 0 1758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S013.holds0_11 347 3394 (by decide +kernel)) (Block.ok.part Edge16S104S013.holds0_12 0 1758 (by decide +kernel)))

theorem holds19_136 : Block.ok 16 data19_136 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S013.data0_9 2570 1171) (Block.add Edge16S104S013.data0_10 (Block.part Edge16S104S013.data0_11 0 347)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S013.holds0_9 2570 1171 (by decide +kernel)) (Block.ok.add Edge16S104S013.holds0_10 (Block.ok.part Edge16S104S013.holds0_11 0 347 (by decide +kernel))))

theorem holds19_135 : Block.ok 16 data19_135 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S013.data0_8 1119 2623) (Block.part Edge16S104S013.data0_9 0 2570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S013.holds0_8 1119 2623 (by decide +kernel)) (Block.ok.part Edge16S104S013.holds0_9 0 2570 (by decide +kernel)))

theorem holds19_134 : Block.ok 16 data19_134 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S013.data0_6 3491 250) (Block.add Edge16S104S013.data0_7 (Block.part Edge16S104S013.data0_8 0 1119)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S013.holds0_6 3491 250 (by decide +kernel)) (Block.ok.add Edge16S104S013.holds0_7 (Block.ok.part Edge16S104S013.holds0_8 0 1119 (by decide +kernel))))

theorem holds19_133 : Block.ok 16 data19_133 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S013.data0_5 2147 1594) (Block.part Edge16S104S013.data0_6 0 3491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S013.holds0_5 2147 1594 (by decide +kernel)) (Block.ok.part Edge16S104S013.holds0_6 0 3491 (by decide +kernel)))

theorem holds19_132 : Block.ok 16 data19_132 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S013.data0_4 760 2982) (Block.part Edge16S104S013.data0_5 0 2147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S013.holds0_4 760 2982 (by decide +kernel)) (Block.ok.part Edge16S104S013.holds0_5 0 2147 (by decide +kernel)))

theorem holds19_131 : Block.ok 16 data19_131 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S013.data0_2 3072 669) (Block.add Edge16S104S013.data0_3 (Block.part Edge16S104S013.data0_4 0 760)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S013.holds0_2 3072 669 (by decide +kernel)) (Block.ok.add Edge16S104S013.holds0_3 (Block.ok.part Edge16S104S013.holds0_4 0 760 (by decide +kernel))))

theorem holds19_130 : Block.ok 16 data19_130 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S013.data0_1 1545 2196) (Block.part Edge16S104S013.data0_2 0 3072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S013.holds0_1 1545 2196 (by decide +kernel)) (Block.ok.part Edge16S104S013.holds0_2 0 3072 (by decide +kernel)))

theorem holds19_129 : Block.ok 16 data19_129 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S013.data0_0 47 3694) (Block.part Edge16S104S013.data0_1 0 1545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S013.holds0_0 47 3694 (by decide +kernel)) (Block.ok.part Edge16S104S013.holds0_1 0 1545 (by decide +kernel)))

theorem holds19_128 : Block.ok 16 data19_128 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S012.data0_11 2261 1480) (Block.add Edge16S104S012.data0_12 (Block.part Edge16S104S013.data0_0 0 47)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S012.holds0_11 2261 1480 (by decide +kernel)) (Block.ok.add Edge16S104S012.holds0_12 (Block.ok.part Edge16S104S013.holds0_0 0 47 (by decide +kernel))))

theorem holds19_127 : Block.ok 16 data19_127 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S012.data0_10 760 2981) (Block.part Edge16S104S012.data0_11 0 2261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S012.holds0_10 760 2981 (by decide +kernel)) (Block.ok.part Edge16S104S012.holds0_11 0 2261 (by decide +kernel)))

theorem holds19_126 : Block.ok 16 data19_126 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S012.data0_8 3007 735) (Block.add Edge16S104S012.data0_9 (Block.part Edge16S104S012.data0_10 0 760)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S012.holds0_8 3007 735 (by decide +kernel)) (Block.ok.add Edge16S104S012.holds0_9 (Block.ok.part Edge16S104S012.holds0_10 0 760 (by decide +kernel))))

theorem holds19_125 : Block.ok 16 data19_125 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S012.data0_7 1479 2262) (Block.part Edge16S104S012.data0_8 0 3007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S012.holds0_7 1479 2262 (by decide +kernel)) (Block.ok.part Edge16S104S012.holds0_8 0 3007 (by decide +kernel)))

theorem holds19_124 : Block.ok 16 data19_124 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S012.data0_6 82 3659) (Block.part Edge16S104S012.data0_7 0 1479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S012.holds0_6 82 3659 (by decide +kernel)) (Block.ok.part Edge16S104S012.holds0_7 0 1479 (by decide +kernel)))

theorem holds19_123 : Block.ok 16 data19_123 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S012.data0_4 2315 1427) (Block.add Edge16S104S012.data0_5 (Block.part Edge16S104S012.data0_6 0 82)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S012.holds0_4 2315 1427 (by decide +kernel)) (Block.ok.add Edge16S104S012.holds0_5 (Block.ok.part Edge16S104S012.holds0_6 0 82 (by decide +kernel))))

theorem holds19_122 : Block.ok 16 data19_122 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S012.data0_3 747 2994) (Block.part Edge16S104S012.data0_4 0 2315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S012.holds0_3 747 2994 (by decide +kernel)) (Block.ok.part Edge16S104S012.holds0_4 0 2315 (by decide +kernel)))

theorem holds19_121 : Block.ok 16 data19_121 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S012.data0_1 2977 764) (Block.add Edge16S104S012.data0_2 (Block.part Edge16S104S012.data0_3 0 747)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S012.holds0_1 2977 764 (by decide +kernel)) (Block.ok.add Edge16S104S012.holds0_2 (Block.ok.part Edge16S104S012.holds0_3 0 747 (by decide +kernel))))

theorem holds19_120 : Block.ok 16 data19_120 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S012.data0_0 1299 2442) (Block.part Edge16S104S012.data0_1 0 2977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S012.holds0_0 1299 2442 (by decide +kernel)) (Block.ok.part Edge16S104S012.holds0_1 0 2977 (by decide +kernel)))

theorem holds19_119 : Block.ok 16 data19_119 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S011.data0_11 3395 346) (Block.add Edge16S104S011.data0_12 (Block.part Edge16S104S012.data0_0 0 1299)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S011.holds0_11 3395 346 (by decide +kernel)) (Block.ok.add Edge16S104S011.holds0_12 (Block.ok.part Edge16S104S012.holds0_0 0 1299 (by decide +kernel))))

theorem holds19_118 : Block.ok 16 data19_118 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S011.data0_10 1836 1905) (Block.part Edge16S104S011.data0_11 0 3395))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S011.holds0_10 1836 1905 (by decide +kernel)) (Block.ok.part Edge16S104S011.holds0_11 0 3395 (by decide +kernel)))

theorem holds19_117 : Block.ok 16 data19_117 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S011.data0_9 237 3504) (Block.part Edge16S104S011.data0_10 0 1836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S011.holds0_9 237 3504 (by decide +kernel)) (Block.ok.part Edge16S104S011.holds0_10 0 1836 (by decide +kernel)))

theorem holds19_116 : Block.ok 16 data19_116 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S011.data0_7 2447 1294) (Block.add Edge16S104S011.data0_8 (Block.part Edge16S104S011.data0_9 0 237)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S011.holds0_7 2447 1294 (by decide +kernel)) (Block.ok.add Edge16S104S011.holds0_8 (Block.ok.part Edge16S104S011.holds0_9 0 237 (by decide +kernel))))

theorem holds19_115 : Block.ok 16 data19_115 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S011.data0_6 922 2819) (Block.part Edge16S104S011.data0_7 0 2447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S011.holds0_6 922 2819 (by decide +kernel)) (Block.ok.part Edge16S104S011.holds0_7 0 2447 (by decide +kernel)))

theorem holds19_114 : Block.ok 16 data19_114 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S011.data0_4 3311 431) (Block.add Edge16S104S011.data0_5 (Block.part Edge16S104S011.data0_6 0 922)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S011.holds0_4 3311 431 (by decide +kernel)) (Block.ok.add Edge16S104S011.holds0_5 (Block.ok.part Edge16S104S011.holds0_6 0 922 (by decide +kernel))))

theorem holds19_113 : Block.ok 16 data19_113 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S011.data0_3 1860 1881) (Block.part Edge16S104S011.data0_4 0 3311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S011.holds0_3 1860 1881 (by decide +kernel)) (Block.ok.part Edge16S104S011.holds0_4 0 3311 (by decide +kernel)))

theorem holds19_112 : Block.ok 16 data19_112 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S011.data0_2 467 3274) (Block.part Edge16S104S011.data0_3 0 1860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S011.holds0_2 467 3274 (by decide +kernel)) (Block.ok.part Edge16S104S011.holds0_3 0 1860 (by decide +kernel)))

theorem holds19_111 : Block.ok 16 data19_111 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S011.data0_0 2721 1020) (Block.add Edge16S104S011.data0_1 (Block.part Edge16S104S011.data0_2 0 467)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S011.holds0_0 2721 1020 (by decide +kernel)) (Block.ok.add Edge16S104S011.holds0_1 (Block.ok.part Edge16S104S011.holds0_2 0 467 (by decide +kernel))))

theorem holds19_110 : Block.ok 16 data19_110 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S010.data0_12 1335 2407) (Block.part Edge16S104S011.data0_0 0 2721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S010.holds0_12 1335 2407 (by decide +kernel)) (Block.ok.part Edge16S104S011.holds0_0 0 2721 (by decide +kernel)))

theorem holds19_109 : Block.ok 16 data19_109 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S010.data0_10 3560 181) (Block.add Edge16S104S010.data0_11 (Block.part Edge16S104S010.data0_12 0 1335)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S010.holds0_10 3560 181 (by decide +kernel)) (Block.ok.add Edge16S104S010.holds0_11 (Block.ok.part Edge16S104S010.holds0_12 0 1335 (by decide +kernel))))

theorem holds19_108 : Block.ok 16 data19_108 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S010.data0_9 2117 1624) (Block.part Edge16S104S010.data0_10 0 3560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S010.holds0_9 2117 1624 (by decide +kernel)) (Block.ok.part Edge16S104S010.holds0_10 0 3560 (by decide +kernel)))

theorem holds19_107 : Block.ok 16 data19_107 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S010.data0_8 447 3295) (Block.part Edge16S104S010.data0_9 0 2117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S010.holds0_8 447 3295 (by decide +kernel)) (Block.ok.part Edge16S104S010.holds0_9 0 2117 (by decide +kernel)))

theorem holds19_106 : Block.ok 16 data19_106 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S010.data0_6 2441 1300) (Block.add Edge16S104S010.data0_7 (Block.part Edge16S104S010.data0_8 0 447)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S010.holds0_6 2441 1300 (by decide +kernel)) (Block.ok.add Edge16S104S010.holds0_7 (Block.ok.part Edge16S104S010.holds0_8 0 447 (by decide +kernel))))
