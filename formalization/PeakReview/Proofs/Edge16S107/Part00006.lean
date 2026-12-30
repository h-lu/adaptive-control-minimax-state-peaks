module

public import PeakReview.Proofs.Edge16S107S000.Part00018
public import PeakReview.Proofs.Edge16S107S001.Part00020
public import PeakReview.Proofs.Edge16S107S002.Part00022
public import PeakReview.Proofs.Edge16S107S003.Part00023
public import PeakReview.Proofs.Edge16S107S004.Part00023
public import PeakReview.Proofs.Edge16S107S005.Part00026
public import PeakReview.Proofs.Edge16S107S006.Part00031
public import PeakReview.Proofs.Edge16S107S007.Part00035
public import PeakReview.Proofs.Edge16S107S008.Part00032
public import PeakReview.Proofs.Edge16S107S009.Part00028
public import PeakReview.Proofs.Edge16S107S010.Part00028
public import PeakReview.Proofs.Edge16S107S011.Part00029
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S107.Data

/-! Terminal root 16. The kernel checks every transition on 168,772 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds20_140 : Block.ok 16 data20_140 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S011.data0_11 3653 152) Edge16S107S011.data0_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S011.holds0_11 3653 152 (by decide +kernel)) Edge16S107S011.holds0_12)

theorem holds20_139 : Block.ok 16 data20_139 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S011.data0_10 3379 425) (Block.part Edge16S107S011.data0_11 0 3653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S011.holds0_10 3379 425 (by decide +kernel)) (Block.ok.part Edge16S107S011.holds0_11 0 3653 (by decide +kernel)))

theorem holds20_138 : Block.ok 16 data20_138 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S011.data0_9 3031 774) (Block.part Edge16S107S011.data0_10 0 3379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S011.holds0_9 3031 774 (by decide +kernel)) (Block.ok.part Edge16S107S011.holds0_10 0 3379 (by decide +kernel)))

theorem holds20_137 : Block.ok 16 data20_137 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S011.data0_8 2596 1208) (Block.part Edge16S107S011.data0_9 0 3031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S011.holds0_8 2596 1208 (by decide +kernel)) (Block.ok.part Edge16S107S011.holds0_9 0 3031 (by decide +kernel)))

theorem holds20_136 : Block.ok 16 data20_136 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S011.data0_7 2362 1443) (Block.part Edge16S107S011.data0_8 0 2596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S011.holds0_7 2362 1443 (by decide +kernel)) (Block.ok.part Edge16S107S011.holds0_8 0 2596 (by decide +kernel)))

theorem holds20_135 : Block.ok 16 data20_135 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S011.data0_6 2104 1700) (Block.part Edge16S107S011.data0_7 0 2362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S011.holds0_6 2104 1700 (by decide +kernel)) (Block.ok.part Edge16S107S011.holds0_7 0 2362 (by decide +kernel)))

theorem holds20_134 : Block.ok 16 data20_134 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S011.data0_5 1634 2171) (Block.part Edge16S107S011.data0_6 0 2104))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S011.holds0_5 1634 2171 (by decide +kernel)) (Block.ok.part Edge16S107S011.holds0_6 0 2104 (by decide +kernel)))

theorem holds20_133 : Block.ok 16 data20_133 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S011.data0_4 962 2842) (Block.part Edge16S107S011.data0_5 0 1634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S011.holds0_4 962 2842 (by decide +kernel)) (Block.ok.part Edge16S107S011.holds0_5 0 1634 (by decide +kernel)))

theorem holds20_132 : Block.ok 16 data20_132 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S011.data0_3 440 3365) (Block.part Edge16S107S011.data0_4 0 962))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S011.holds0_3 440 3365 (by decide +kernel)) (Block.ok.part Edge16S107S011.holds0_4 0 962 (by decide +kernel)))

theorem holds20_131 : Block.ok 16 data20_131 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S011.data0_1 3683 122) (Block.add Edge16S107S011.data0_2 (Block.part Edge16S107S011.data0_3 0 440)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S011.holds0_1 3683 122 (by decide +kernel)) (Block.ok.add Edge16S107S011.holds0_2 (Block.ok.part Edge16S107S011.holds0_3 0 440 (by decide +kernel))))

theorem holds20_130 : Block.ok 16 data20_130 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S011.data0_0 3289 515) (Block.part Edge16S107S011.data0_1 0 3683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S011.holds0_0 3289 515 (by decide +kernel)) (Block.ok.part Edge16S107S011.holds0_1 0 3683 (by decide +kernel)))

theorem holds20_129 : Block.ok 16 data20_129 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S010.data0_12 2860 945) (Block.part Edge16S107S011.data0_0 0 3289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S010.holds0_12 2860 945 (by decide +kernel)) (Block.ok.part Edge16S107S011.holds0_0 0 3289 (by decide +kernel)))

theorem holds20_128 : Block.ok 16 data20_128 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S010.data0_11 2433 1371) (Block.part Edge16S107S010.data0_12 0 2860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S010.holds0_11 2433 1371 (by decide +kernel)) (Block.ok.part Edge16S107S010.holds0_12 0 2860 (by decide +kernel)))

theorem holds20_127 : Block.ok 16 data20_127 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S010.data0_10 1946 1859) (Block.part Edge16S107S010.data0_11 0 2433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S010.holds0_10 1946 1859 (by decide +kernel)) (Block.ok.part Edge16S107S010.holds0_11 0 2433 (by decide +kernel)))

theorem holds20_126 : Block.ok 16 data20_126 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S010.data0_9 1377 2427) (Block.part Edge16S107S010.data0_10 0 1946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S010.holds0_9 1377 2427 (by decide +kernel)) (Block.ok.part Edge16S107S010.holds0_10 0 1946 (by decide +kernel)))

theorem holds20_125 : Block.ok 16 data20_125 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S010.data0_8 922 2883) (Block.part Edge16S107S010.data0_9 0 1377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S010.holds0_8 922 2883 (by decide +kernel)) (Block.ok.part Edge16S107S010.holds0_9 0 1377 (by decide +kernel)))

theorem holds20_124 : Block.ok 16 data20_124 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S010.data0_7 361 3443) (Block.part Edge16S107S010.data0_8 0 922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S010.holds0_7 361 3443 (by decide +kernel)) (Block.ok.part Edge16S107S010.holds0_8 0 922 (by decide +kernel)))

theorem holds20_123 : Block.ok 16 data20_123 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S010.data0_5 3622 182) (Block.add Edge16S107S010.data0_6 (Block.part Edge16S107S010.data0_7 0 361)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S010.holds0_5 3622 182 (by decide +kernel)) (Block.ok.add Edge16S107S010.holds0_6 (Block.ok.part Edge16S107S010.holds0_7 0 361 (by decide +kernel))))

theorem holds20_122 : Block.ok 16 data20_122 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S010.data0_4 3122 683) (Block.part Edge16S107S010.data0_5 0 3622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S010.holds0_4 3122 683 (by decide +kernel)) (Block.ok.part Edge16S107S010.holds0_5 0 3622 (by decide +kernel)))

theorem holds20_121 : Block.ok 16 data20_121 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S010.data0_3 2622 1182) (Block.part Edge16S107S010.data0_4 0 3122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S010.holds0_3 2622 1182 (by decide +kernel)) (Block.ok.part Edge16S107S010.holds0_4 0 3122 (by decide +kernel)))

theorem holds20_120 : Block.ok 16 data20_120 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S010.data0_2 2086 1719) (Block.part Edge16S107S010.data0_3 0 2622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S010.holds0_2 2086 1719 (by decide +kernel)) (Block.ok.part Edge16S107S010.holds0_3 0 2622 (by decide +kernel)))

theorem holds20_119 : Block.ok 16 data20_119 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S010.data0_1 1524 2280) (Block.part Edge16S107S010.data0_2 0 2086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S010.holds0_1 1524 2280 (by decide +kernel)) (Block.ok.part Edge16S107S010.holds0_2 0 2086 (by decide +kernel)))

theorem holds20_118 : Block.ok 16 data20_118 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S010.data0_0 930 2874) (Block.part Edge16S107S010.data0_1 0 1524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S010.holds0_0 930 2874 (by decide +kernel)) (Block.ok.part Edge16S107S010.holds0_1 0 1524 (by decide +kernel)))

theorem holds20_117 : Block.ok 16 data20_117 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S009.data0_12 436 3369) (Block.part Edge16S107S010.data0_0 0 930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S009.holds0_12 436 3369 (by decide +kernel)) (Block.ok.part Edge16S107S010.holds0_0 0 930 (by decide +kernel)))

theorem holds20_116 : Block.ok 16 data20_116 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S009.data0_10 3683 122) (Block.add Edge16S107S009.data0_11 (Block.part Edge16S107S009.data0_12 0 436)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S009.holds0_10 3683 122 (by decide +kernel)) (Block.ok.add Edge16S107S009.holds0_11 (Block.ok.part Edge16S107S009.holds0_12 0 436 (by decide +kernel))))

theorem holds20_115 : Block.ok 16 data20_115 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S009.data0_9 3113 691) (Block.part Edge16S107S009.data0_10 0 3683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S009.holds0_9 3113 691 (by decide +kernel)) (Block.ok.part Edge16S107S009.holds0_10 0 3683 (by decide +kernel)))

theorem holds20_114 : Block.ok 16 data20_114 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S009.data0_8 2444 1361) (Block.part Edge16S107S009.data0_9 0 3113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S009.holds0_8 2444 1361 (by decide +kernel)) (Block.ok.part Edge16S107S009.holds0_9 0 3113 (by decide +kernel)))

theorem holds20_113 : Block.ok 16 data20_113 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S009.data0_7 1726 2078) (Block.part Edge16S107S009.data0_8 0 2444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S009.holds0_7 1726 2078 (by decide +kernel)) (Block.ok.part Edge16S107S009.holds0_8 0 2444 (by decide +kernel)))

theorem holds20_112 : Block.ok 16 data20_112 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S009.data0_6 959 2846) (Block.part Edge16S107S009.data0_7 0 1726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S009.holds0_6 959 2846 (by decide +kernel)) (Block.ok.part Edge16S107S009.holds0_7 0 1726 (by decide +kernel)))

theorem holds20_111 : Block.ok 16 data20_111 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S009.data0_5 252 3552) (Block.part Edge16S107S009.data0_6 0 959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S009.holds0_5 252 3552 (by decide +kernel)) (Block.ok.part Edge16S107S009.holds0_6 0 959 (by decide +kernel)))

theorem holds20_110 : Block.ok 16 data20_110 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S009.data0_3 3615 189) (Block.add Edge16S107S009.data0_4 (Block.part Edge16S107S009.data0_5 0 252)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S009.holds0_3 3615 189 (by decide +kernel)) (Block.ok.add Edge16S107S009.holds0_4 (Block.ok.part Edge16S107S009.holds0_5 0 252 (by decide +kernel))))

theorem holds20_109 : Block.ok 16 data20_109 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S009.data0_2 3161 644) (Block.part Edge16S107S009.data0_3 0 3615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S009.holds0_2 3161 644 (by decide +kernel)) (Block.ok.part Edge16S107S009.holds0_3 0 3615 (by decide +kernel)))

theorem holds20_108 : Block.ok 16 data20_108 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S009.data0_1 2771 1033) (Block.part Edge16S107S009.data0_2 0 3161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S009.holds0_1 2771 1033 (by decide +kernel)) (Block.ok.part Edge16S107S009.holds0_2 0 3161 (by decide +kernel)))

theorem holds20_107 : Block.ok 16 data20_107 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S009.data0_0 2291 1513) (Block.part Edge16S107S009.data0_1 0 2771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S009.holds0_0 2291 1513 (by decide +kernel)) (Block.ok.part Edge16S107S009.holds0_1 0 2771 (by decide +kernel)))

theorem holds20_106 : Block.ok 16 data20_106 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S008.data0_12 1759 2046) (Block.part Edge16S107S009.data0_0 0 2291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S008.holds0_12 1759 2046 (by decide +kernel)) (Block.ok.part Edge16S107S009.holds0_0 0 2291 (by decide +kernel)))

theorem holds20_105 : Block.ok 16 data20_105 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S008.data0_11 1190 2614) (Block.part Edge16S107S008.data0_12 0 1759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S008.holds0_11 1190 2614 (by decide +kernel)) (Block.ok.part Edge16S107S008.holds0_12 0 1759 (by decide +kernel)))

theorem holds20_104 : Block.ok 16 data20_104 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S008.data0_10 723 3082) (Block.part Edge16S107S008.data0_11 0 1190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S008.holds0_10 723 3082 (by decide +kernel)) (Block.ok.part Edge16S107S008.holds0_11 0 1190 (by decide +kernel)))

theorem holds20_103 : Block.ok 16 data20_103 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S008.data0_9 215 3589) (Block.part Edge16S107S008.data0_10 0 723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S008.holds0_9 215 3589 (by decide +kernel)) (Block.ok.part Edge16S107S008.holds0_10 0 723 (by decide +kernel)))

theorem holds20_102 : Block.ok 16 data20_102 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S008.data0_7 3558 246) (Block.add Edge16S107S008.data0_8 (Block.part Edge16S107S008.data0_9 0 215)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S008.holds0_7 3558 246 (by decide +kernel)) (Block.ok.add Edge16S107S008.holds0_8 (Block.ok.part Edge16S107S008.holds0_9 0 215 (by decide +kernel))))

theorem holds20_101 : Block.ok 16 data20_101 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S008.data0_6 2981 824) (Block.part Edge16S107S008.data0_7 0 3558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S008.holds0_6 2981 824 (by decide +kernel)) (Block.ok.part Edge16S107S008.holds0_7 0 3558 (by decide +kernel)))

theorem holds20_100 : Block.ok 16 data20_100 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S008.data0_5 2440 1364) (Block.part Edge16S107S008.data0_6 0 2981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S008.holds0_5 2440 1364 (by decide +kernel)) (Block.ok.part Edge16S107S008.holds0_6 0 2981 (by decide +kernel)))

theorem holds20_99 : Block.ok 16 data20_99 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S008.data0_4 1775 2030) (Block.part Edge16S107S008.data0_5 0 2440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S008.holds0_4 1775 2030 (by decide +kernel)) (Block.ok.part Edge16S107S008.holds0_5 0 2440 (by decide +kernel)))
