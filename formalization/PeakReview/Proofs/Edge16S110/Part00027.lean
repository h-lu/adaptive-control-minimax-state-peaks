module

public import PeakReview.Proofs.Edge16S110.Part00020

/-! Terminal root 16. The kernel checks every transition on 168,599 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S002.data0_5 1202 2736) (Block.part Edge16S110S002.data0_6 0 1770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S002.holds0_5 1202 2736 (by decide +kernel)) (Block.ok.part Edge16S110S002.holds0_6 0 1770 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S002.data0_4 391 3547) (Block.part Edge16S110S002.data0_5 0 1202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S002.holds0_4 391 3547 (by decide +kernel)) (Block.ok.part Edge16S110S002.holds0_5 0 1202 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S002.data0_2 3706 232) (Block.add Edge16S110S002.data0_3 (Block.part Edge16S110S002.data0_4 0 391)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S002.holds0_2 3706 232 (by decide +kernel)) (Block.ok.add Edge16S110S002.holds0_3 (Block.ok.part Edge16S110S002.holds0_4 0 391 (by decide +kernel))))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S002.data0_1 2982 956) (Block.part Edge16S110S002.data0_2 0 3706))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S002.holds0_1 2982 956 (by decide +kernel)) (Block.ok.part Edge16S110S002.holds0_2 0 3706 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S002.data0_0 2401 1536) (Block.part Edge16S110S002.data0_1 0 2982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S002.holds0_0 2401 1536 (by decide +kernel)) (Block.ok.part Edge16S110S002.holds0_1 0 2982 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S001.data0_12 1923 2015) (Block.part Edge16S110S002.data0_0 0 2401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S001.holds0_12 1923 2015 (by decide +kernel)) (Block.ok.part Edge16S110S002.holds0_0 0 2401 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S001.data0_11 1388 2550) (Block.part Edge16S110S001.data0_12 0 1923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S001.holds0_11 1388 2550 (by decide +kernel)) (Block.ok.part Edge16S110S001.holds0_12 0 1923 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S001.data0_10 925 3013) (Block.part Edge16S110S001.data0_11 0 1388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S001.holds0_10 925 3013 (by decide +kernel)) (Block.ok.part Edge16S110S001.holds0_11 0 1388 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S001.data0_9 354 3584) (Block.part Edge16S110S001.data0_10 0 925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S001.holds0_9 354 3584 (by decide +kernel)) (Block.ok.part Edge16S110S001.holds0_10 0 925 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S001.data0_7 3825 113) (Block.add Edge16S110S001.data0_8 (Block.part Edge16S110S001.data0_9 0 354)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S001.holds0_7 3825 113 (by decide +kernel)) (Block.ok.add Edge16S110S001.holds0_8 (Block.ok.part Edge16S110S001.holds0_9 0 354 (by decide +kernel))))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S001.data0_6 3356 581) (Block.part Edge16S110S001.data0_7 0 3825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S001.holds0_6 3356 581 (by decide +kernel)) (Block.ok.part Edge16S110S001.holds0_7 0 3825 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S001.data0_5 2830 1108) (Block.part Edge16S110S001.data0_6 0 3356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S001.holds0_5 2830 1108 (by decide +kernel)) (Block.ok.part Edge16S110S001.holds0_6 0 3356 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S001.data0_4 2395 1543) (Block.part Edge16S110S001.data0_5 0 2830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S001.holds0_4 2395 1543 (by decide +kernel)) (Block.ok.part Edge16S110S001.holds0_5 0 2830 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S001.data0_3 2043 1895) (Block.part Edge16S110S001.data0_4 0 2395))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S001.holds0_3 2043 1895 (by decide +kernel)) (Block.ok.part Edge16S110S001.holds0_4 0 2395 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S001.data0_2 1677 2261) (Block.part Edge16S110S001.data0_3 0 2043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S001.holds0_2 1677 2261 (by decide +kernel)) (Block.ok.part Edge16S110S001.holds0_3 0 2043 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S001.data0_1 1090 2848) (Block.part Edge16S110S001.data0_2 0 1677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S001.holds0_1 1090 2848 (by decide +kernel)) (Block.ok.part Edge16S110S001.holds0_2 0 1677 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S001.data0_0 467 3470) (Block.part Edge16S110S001.data0_1 0 1090))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S001.holds0_0 467 3470 (by decide +kernel)) (Block.ok.part Edge16S110S001.holds0_1 0 1090 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S000.data0_11 3588 350) (Block.add Edge16S110S000.data0_12 (Block.part Edge16S110S001.data0_0 0 467)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S000.holds0_11 3588 350 (by decide +kernel)) (Block.ok.add Edge16S110S000.holds0_12 (Block.ok.part Edge16S110S001.holds0_0 0 467 (by decide +kernel))))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S000.data0_10 3103 835) (Block.part Edge16S110S000.data0_11 0 3588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S000.holds0_10 3103 835 (by decide +kernel)) (Block.ok.part Edge16S110S000.holds0_11 0 3588 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S000.data0_9 2576 1362) (Block.part Edge16S110S000.data0_10 0 3103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S000.holds0_9 2576 1362 (by decide +kernel)) (Block.ok.part Edge16S110S000.holds0_10 0 3103 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S000.data0_8 2179 1759) (Block.part Edge16S110S000.data0_9 0 2576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S000.holds0_8 2179 1759 (by decide +kernel)) (Block.ok.part Edge16S110S000.holds0_9 0 2576 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S000.data0_7 1803 2135) (Block.part Edge16S110S000.data0_8 0 2179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S000.holds0_7 1803 2135 (by decide +kernel)) (Block.ok.part Edge16S110S000.holds0_8 0 2179 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S000.data0_6 1465 2472) (Block.part Edge16S110S000.data0_7 0 1803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S000.holds0_6 1465 2472 (by decide +kernel)) (Block.ok.part Edge16S110S000.holds0_7 0 1803 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S000.data0_5 1119 2819) (Block.part Edge16S110S000.data0_6 0 1465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S000.holds0_5 1119 2819 (by decide +kernel)) (Block.ok.part Edge16S110S000.holds0_6 0 1465 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S000.data0_4 753 3185) (Block.part Edge16S110S000.data0_5 0 1119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S000.holds0_4 753 3185 (by decide +kernel)) (Block.ok.part Edge16S110S000.holds0_5 0 1119 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S000.data0_3 435 3503) (Block.part Edge16S110S000.data0_4 0 753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S000.holds0_3 435 3503 (by decide +kernel)) (Block.ok.part Edge16S110S000.holds0_4 0 753 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S000.data0_2 209 3729) (Block.part Edge16S110S000.data0_3 0 435))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S000.holds0_2 209 3729 (by decide +kernel)) (Block.ok.part Edge16S110S000.holds0_3 0 435 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S000.data0_1 59 3879) (Block.part Edge16S110S000.data0_2 0 209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S000.holds0_1 59 3879 (by decide +kernel)) (Block.ok.part Edge16S110S000.holds0_2 0 209 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add Edge16S110S000.data0_0 (Block.part Edge16S110S000.data0_1 0 59))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add Edge16S110S000.holds0_0 (Block.ok.part Edge16S110S000.holds0_1 0 59 (by decide +kernel)))

theorem holds18_115 : Block.ok 16 data18_115 :=
  Block.pass (b := (Block.add (Block.part data19_153 2569 1452) data19_154)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_153 2569 1452 (by decide +kernel)) holds19_154)

theorem holds18_114 : Block.ok 16 data18_114 :=
  Block.pass (b := (Block.add (Block.part data19_152 1081 2940) (Block.part data19_153 0 2569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_152 1081 2940 (by decide +kernel)) (Block.ok.part holds19_153 0 2569 (by decide +kernel)))

theorem holds18_113 : Block.ok 16 data18_113 :=
  Block.pass (b := (Block.add (Block.part data19_150 3539 482) (Block.add data19_151 (Block.part data19_152 0 1081)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_150 3539 482 (by decide +kernel)) (Block.ok.add holds19_151 (Block.ok.part holds19_152 0 1081 (by decide +kernel))))

theorem holds18_112 : Block.ok 16 data18_112 :=
  Block.pass (b := (Block.add (Block.part data19_149 1999 2022) (Block.part data19_150 0 3539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_149 1999 2022 (by decide +kernel)) (Block.ok.part holds19_150 0 3539 (by decide +kernel)))

theorem holds18_111 : Block.ok 16 data18_111 :=
  Block.pass (b := (Block.add (Block.part data19_148 363 3658) (Block.part data19_149 0 1999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_148 363 3658 (by decide +kernel)) (Block.ok.part holds19_149 0 1999 (by decide +kernel)))

theorem holds18_110 : Block.ok 16 data18_110 :=
  Block.pass (b := (Block.add (Block.part data19_146 2714 1307) (Block.add data19_147 (Block.part data19_148 0 363)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_146 2714 1307 (by decide +kernel)) (Block.ok.add holds19_147 (Block.ok.part holds19_148 0 363 (by decide +kernel))))

theorem holds18_109 : Block.ok 16 data18_109 :=
  Block.pass (b := (Block.add (Block.part data19_145 989 3032) (Block.part data19_146 0 2714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_145 989 3032 (by decide +kernel)) (Block.ok.part holds19_146 0 2714 (by decide +kernel)))

theorem holds18_108 : Block.ok 16 data18_108 :=
  Block.pass (b := (Block.add (Block.part data19_143 3301 720) (Block.add data19_144 (Block.part data19_145 0 989)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_143 3301 720 (by decide +kernel)) (Block.ok.add holds19_144 (Block.ok.part holds19_145 0 989 (by decide +kernel))))

theorem holds18_107 : Block.ok 16 data18_107 :=
  Block.pass (b := (Block.add (Block.part data19_142 1544 2477) (Block.part data19_143 0 3301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_142 1544 2477 (by decide +kernel)) (Block.ok.part holds19_143 0 3301 (by decide +kernel)))

theorem holds18_106 : Block.ok 16 data18_106 :=
  Block.pass (b := (Block.add (Block.part data19_140 3843 178) (Block.add data19_141 (Block.part data19_142 0 1544)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_140 3843 178 (by decide +kernel)) (Block.ok.add holds19_141 (Block.ok.part holds19_142 0 1544 (by decide +kernel))))

theorem holds18_105 : Block.ok 16 data18_105 :=
  Block.pass (b := (Block.add (Block.part data19_139 2164 1857) (Block.part data19_140 0 3843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_139 2164 1857 (by decide +kernel)) (Block.ok.part holds19_140 0 3843 (by decide +kernel)))

theorem holds18_104 : Block.ok 16 data18_104 :=
  Block.pass (b := (Block.add (Block.part data19_138 521 3500) (Block.part data19_139 0 2164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_138 521 3500 (by decide +kernel)) (Block.ok.part holds19_139 0 2164 (by decide +kernel)))

theorem holds18_103 : Block.ok 16 data18_103 :=
  Block.pass (b := (Block.add (Block.part data19_136 2932 1089) (Block.add data19_137 (Block.part data19_138 0 521)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_136 2932 1089 (by decide +kernel)) (Block.ok.add holds19_137 (Block.ok.part holds19_138 0 521 (by decide +kernel))))
