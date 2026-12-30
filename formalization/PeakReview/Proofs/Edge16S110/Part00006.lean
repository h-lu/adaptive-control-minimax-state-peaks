module

public import PeakReview.Proofs.Edge16S110S000.Part00013
public import PeakReview.Proofs.Edge16S110S001.Part00015
public import PeakReview.Proofs.Edge16S110S002.Part00017
public import PeakReview.Proofs.Edge16S110S003.Part00020
public import PeakReview.Proofs.Edge16S110S004.Part00025
public import PeakReview.Proofs.Edge16S110S005.Part00030
public import PeakReview.Proofs.Edge16S110S006.Part00034
public import PeakReview.Proofs.Edge16S110S007.Part00044
public import PeakReview.Proofs.Edge16S110S008.Part00050
public import PeakReview.Proofs.Edge16S110S009.Part00049
public import PeakReview.Proofs.Edge16S110S010.Part00050
public import PeakReview.Proofs.Edge16S110S011.Part00050
public import PeakReview.Proofs.Edge16S110S012.Part00042
public import PeakReview.Proofs.Edge16S110S013.Part00043
public import PeakReview.Proofs.Edge16S110S014.Part00041
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S110.Data

/-! Terminal root 16. The kernel checks every transition on 168,881 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds19_154 : Block.ok 16 data19_154 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S014.data0_11 3070 868) Edge16S110S014.data0_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S014.holds0_11 3070 868 (by decide +kernel)) Edge16S110S014.holds0_12)

theorem holds19_153 : Block.ok 16 data19_153 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S014.data0_10 2046 1892) (Block.part Edge16S110S014.data0_11 0 3070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S014.holds0_10 2046 1892 (by decide +kernel)) (Block.ok.part Edge16S110S014.holds0_11 0 3070 (by decide +kernel)))

theorem holds19_152 : Block.ok 16 data19_152 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S014.data0_9 1064 2874) (Block.part Edge16S110S014.data0_10 0 2046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S014.holds0_9 1064 2874 (by decide +kernel)) (Block.ok.part Edge16S110S014.holds0_10 0 2046 (by decide +kernel)))

theorem holds19_151 : Block.ok 16 data19_151 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S014.data0_7 3721 217) (Block.add Edge16S110S014.data0_8 (Block.part Edge16S110S014.data0_9 0 1064)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S014.holds0_7 3721 217 (by decide +kernel)) (Block.ok.add Edge16S110S014.holds0_8 (Block.ok.part Edge16S110S014.holds0_9 0 1064 (by decide +kernel))))

theorem holds19_150 : Block.ok 16 data19_150 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S014.data0_6 2597 1341) (Block.part Edge16S110S014.data0_7 0 3721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S014.holds0_6 2597 1341 (by decide +kernel)) (Block.ok.part Edge16S110S014.holds0_7 0 3721 (by decide +kernel)))

theorem holds19_149 : Block.ok 16 data19_149 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S014.data0_5 1426 2512) (Block.part Edge16S110S014.data0_6 0 2597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S014.holds0_5 1426 2512 (by decide +kernel)) (Block.ok.part Edge16S110S014.holds0_6 0 2597 (by decide +kernel)))

theorem holds19_148 : Block.ok 16 data19_148 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S014.data0_4 377 3561) (Block.part Edge16S110S014.data0_5 0 1426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S014.holds0_4 377 3561 (by decide +kernel)) (Block.ok.part Edge16S110S014.holds0_5 0 1426 (by decide +kernel)))

theorem holds19_147 : Block.ok 16 data19_147 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S014.data0_2 3171 767) (Block.add Edge16S110S014.data0_3 (Block.part Edge16S110S014.data0_4 0 377)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S014.holds0_2 3171 767 (by decide +kernel)) (Block.ok.add Edge16S110S014.holds0_3 (Block.ok.part Edge16S110S014.holds0_4 0 377 (by decide +kernel))))

theorem holds19_146 : Block.ok 16 data19_146 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S014.data0_1 1973 1965) (Block.part Edge16S110S014.data0_2 0 3171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S014.holds0_1 1973 1965 (by decide +kernel)) (Block.ok.part Edge16S110S014.holds0_2 0 3171 (by decide +kernel)))

theorem holds19_145 : Block.ok 16 data19_145 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S014.data0_0 658 3279) (Block.part Edge16S110S014.data0_1 0 1973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S014.holds0_0 658 3279 (by decide +kernel)) (Block.ok.part Edge16S110S014.holds0_1 0 1973 (by decide +kernel)))

theorem holds19_144 : Block.ok 16 data19_144 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S013.data0_11 3431 507) (Block.add Edge16S110S013.data0_12 (Block.part Edge16S110S014.data0_0 0 658)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S013.holds0_11 3431 507 (by decide +kernel)) (Block.ok.add Edge16S110S013.holds0_12 (Block.ok.part Edge16S110S014.holds0_0 0 658 (by decide +kernel))))

theorem holds19_143 : Block.ok 16 data19_143 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S013.data0_10 2278 1660) (Block.part Edge16S110S013.data0_11 0 3431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S013.holds0_10 2278 1660 (by decide +kernel)) (Block.ok.part Edge16S110S013.holds0_11 0 3431 (by decide +kernel)))

theorem holds19_142 : Block.ok 16 data19_142 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S013.data0_9 1150 2788) (Block.part Edge16S110S013.data0_10 0 2278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S013.holds0_9 1150 2788 (by decide +kernel)) (Block.ok.part Edge16S110S013.holds0_10 0 2278 (by decide +kernel)))

theorem holds19_141 : Block.ok 16 data19_141 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S013.data0_7 3870 68) (Block.add Edge16S110S013.data0_8 (Block.part Edge16S110S013.data0_9 0 1150)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S013.holds0_7 3870 68 (by decide +kernel)) (Block.ok.add Edge16S110S013.holds0_8 (Block.ok.part Edge16S110S013.holds0_9 0 1150 (by decide +kernel))))

theorem holds19_140 : Block.ok 16 data19_140 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S013.data0_6 2797 1140) (Block.part Edge16S110S013.data0_7 0 3870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S013.holds0_6 2797 1140 (by decide +kernel)) (Block.ok.part Edge16S110S013.holds0_7 0 3870 (by decide +kernel)))

theorem holds19_139 : Block.ok 16 data19_139 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S013.data0_5 1576 2362) (Block.part Edge16S110S013.data0_6 0 2797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S013.holds0_5 1576 2362 (by decide +kernel)) (Block.ok.part Edge16S110S013.holds0_6 0 2797 (by decide +kernel)))

theorem holds19_138 : Block.ok 16 data19_138 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S013.data0_4 315 3623) (Block.part Edge16S110S013.data0_5 0 1576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S013.holds0_4 315 3623 (by decide +kernel)) (Block.ok.part Edge16S110S013.holds0_5 0 1576 (by decide +kernel)))

theorem holds19_137 : Block.ok 16 data19_137 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S013.data0_2 2896 1042) (Block.add Edge16S110S013.data0_3 (Block.part Edge16S110S013.data0_4 0 315)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S013.holds0_2 2896 1042 (by decide +kernel)) (Block.ok.add Edge16S110S013.holds0_3 (Block.ok.part Edge16S110S013.holds0_4 0 315 (by decide +kernel))))

theorem holds19_136 : Block.ok 16 data19_136 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S013.data0_1 1665 2273) (Block.part Edge16S110S013.data0_2 0 2896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S013.holds0_1 1665 2273 (by decide +kernel)) (Block.ok.part Edge16S110S013.holds0_2 0 2896 (by decide +kernel)))

theorem holds19_135 : Block.ok 16 data19_135 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S013.data0_0 432 3505) (Block.part Edge16S110S013.data0_1 0 1665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S013.holds0_0 432 3505 (by decide +kernel)) (Block.ok.part Edge16S110S013.holds0_1 0 1665 (by decide +kernel)))

theorem holds19_134 : Block.ok 16 data19_134 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S012.data0_11 3069 869) (Block.add Edge16S110S012.data0_12 (Block.part Edge16S110S013.data0_0 0 432)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S012.holds0_11 3069 869 (by decide +kernel)) (Block.ok.add Edge16S110S012.holds0_12 (Block.ok.part Edge16S110S013.holds0_0 0 432 (by decide +kernel))))

theorem holds19_133 : Block.ok 16 data19_133 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S012.data0_10 1700 2238) (Block.part Edge16S110S012.data0_11 0 3069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S012.holds0_10 1700 2238 (by decide +kernel)) (Block.ok.part Edge16S110S012.holds0_11 0 3069 (by decide +kernel)))

theorem holds19_132 : Block.ok 16 data19_132 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S012.data0_9 347 3591) (Block.part Edge16S110S012.data0_10 0 1700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S012.holds0_9 347 3591 (by decide +kernel)) (Block.ok.part Edge16S110S012.holds0_10 0 1700 (by decide +kernel)))

theorem holds19_131 : Block.ok 16 data19_131 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S012.data0_7 2899 1039) (Block.add Edge16S110S012.data0_8 (Block.part Edge16S110S012.data0_9 0 347)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S012.holds0_7 2899 1039 (by decide +kernel)) (Block.ok.add Edge16S110S012.holds0_8 (Block.ok.part Edge16S110S012.holds0_9 0 347 (by decide +kernel))))

theorem holds19_130 : Block.ok 16 data19_130 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S012.data0_6 1578 2359) (Block.part Edge16S110S012.data0_7 0 2899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S012.holds0_6 1578 2359 (by decide +kernel)) (Block.ok.part Edge16S110S012.holds0_7 0 2899 (by decide +kernel)))

theorem holds19_129 : Block.ok 16 data19_129 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S012.data0_5 315 3623) (Block.part Edge16S110S012.data0_6 0 1578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S012.holds0_5 315 3623 (by decide +kernel)) (Block.ok.part Edge16S110S012.holds0_6 0 1578 (by decide +kernel)))

theorem holds19_128 : Block.ok 16 data19_128 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S012.data0_3 3054 884) (Block.add Edge16S110S012.data0_4 (Block.part Edge16S110S012.data0_5 0 315)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S012.holds0_3 3054 884 (by decide +kernel)) (Block.ok.add Edge16S110S012.holds0_4 (Block.ok.part Edge16S110S012.holds0_5 0 315 (by decide +kernel))))

theorem holds19_127 : Block.ok 16 data19_127 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S012.data0_2 1787 2151) (Block.part Edge16S110S012.data0_3 0 3054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S012.holds0_2 1787 2151 (by decide +kernel)) (Block.ok.part Edge16S110S012.holds0_3 0 3054 (by decide +kernel)))

theorem holds19_126 : Block.ok 16 data19_126 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S012.data0_1 443 3495) (Block.part Edge16S110S012.data0_2 0 1787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S012.holds0_1 443 3495 (by decide +kernel)) (Block.ok.part Edge16S110S012.holds0_2 0 1787 (by decide +kernel)))

theorem holds19_125 : Block.ok 16 data19_125 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S011.data0_12 2915 1023) (Block.add Edge16S110S012.data0_0 (Block.part Edge16S110S012.data0_1 0 443)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S011.holds0_12 2915 1023 (by decide +kernel)) (Block.ok.add Edge16S110S012.holds0_0 (Block.ok.part Edge16S110S012.holds0_1 0 443 (by decide +kernel))))

theorem holds19_124 : Block.ok 16 data19_124 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S011.data0_11 1487 2451) (Block.part Edge16S110S011.data0_12 0 2915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S011.holds0_11 1487 2451 (by decide +kernel)) (Block.ok.part Edge16S110S011.holds0_12 0 2915 (by decide +kernel)))

theorem holds19_123 : Block.ok 16 data19_123 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S011.data0_10 269 3669) (Block.part Edge16S110S011.data0_11 0 1487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S011.holds0_10 269 3669 (by decide +kernel)) (Block.ok.part Edge16S110S011.holds0_11 0 1487 (by decide +kernel)))

theorem holds19_122 : Block.ok 16 data19_122 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S011.data0_8 2891 1047) (Block.add Edge16S110S011.data0_9 (Block.part Edge16S110S011.data0_10 0 269)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S011.holds0_8 2891 1047 (by decide +kernel)) (Block.ok.add Edge16S110S011.holds0_9 (Block.ok.part Edge16S110S011.holds0_10 0 269 (by decide +kernel))))

theorem holds19_121 : Block.ok 16 data19_121 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S011.data0_7 1636 2302) (Block.part Edge16S110S011.data0_8 0 2891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S011.holds0_7 1636 2302 (by decide +kernel)) (Block.ok.part Edge16S110S011.holds0_8 0 2891 (by decide +kernel)))

theorem holds19_120 : Block.ok 16 data19_120 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S011.data0_6 282 3655) (Block.part Edge16S110S011.data0_7 0 1636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S011.holds0_6 282 3655 (by decide +kernel)) (Block.ok.part Edge16S110S011.holds0_7 0 1636 (by decide +kernel)))

theorem holds19_119 : Block.ok 16 data19_119 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S011.data0_4 2903 1035) (Block.add Edge16S110S011.data0_5 (Block.part Edge16S110S011.data0_6 0 282)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S011.holds0_4 2903 1035 (by decide +kernel)) (Block.ok.add Edge16S110S011.holds0_5 (Block.ok.part Edge16S110S011.holds0_6 0 282 (by decide +kernel))))

theorem holds19_118 : Block.ok 16 data19_118 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S011.data0_3 1546 2392) (Block.part Edge16S110S011.data0_4 0 2903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S011.holds0_3 1546 2392 (by decide +kernel)) (Block.ok.part Edge16S110S011.holds0_4 0 2903 (by decide +kernel)))

theorem holds19_117 : Block.ok 16 data19_117 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S011.data0_2 217 3721) (Block.part Edge16S110S011.data0_3 0 1546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S011.holds0_2 217 3721 (by decide +kernel)) (Block.ok.part Edge16S110S011.holds0_3 0 1546 (by decide +kernel)))

theorem holds19_116 : Block.ok 16 data19_116 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S011.data0_0 2868 1069) (Block.add Edge16S110S011.data0_1 (Block.part Edge16S110S011.data0_2 0 217)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S011.holds0_0 2868 1069 (by decide +kernel)) (Block.ok.add Edge16S110S011.holds0_1 (Block.ok.part Edge16S110S011.holds0_2 0 217 (by decide +kernel))))

theorem holds19_115 : Block.ok 16 data19_115 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S010.data0_12 1565 2373) (Block.part Edge16S110S011.data0_0 0 2868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S010.holds0_12 1565 2373 (by decide +kernel)) (Block.ok.part Edge16S110S011.holds0_0 0 2868 (by decide +kernel)))

theorem holds19_114 : Block.ok 16 data19_114 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S010.data0_11 265 3673) (Block.part Edge16S110S010.data0_12 0 1565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S010.holds0_11 265 3673 (by decide +kernel)) (Block.ok.part Edge16S110S010.holds0_12 0 1565 (by decide +kernel)))

theorem holds19_113 : Block.ok 16 data19_113 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S010.data0_9 2929 1009) (Block.add Edge16S110S010.data0_10 (Block.part Edge16S110S010.data0_11 0 265)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S010.holds0_9 2929 1009 (by decide +kernel)) (Block.ok.add Edge16S110S010.holds0_10 (Block.ok.part Edge16S110S010.holds0_11 0 265 (by decide +kernel))))
