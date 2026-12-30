module

public import PeakReview.Proofs.Edge16S093.Part00069

/-! Terminal root 16. The kernel checks every transition on 166,347 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S093
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_23 2068 1924) (Block.part data17_24 0 3343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 2068 1924 (by decide +kernel)) (Block.ok.part holds17_24 0 3343 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_22 772 3221) (Block.part data17_23 0 2068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 772 3221 (by decide +kernel)) (Block.ok.part holds17_23 0 2068 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_20 3390 602) (Block.add data17_21 (Block.part data17_22 0 772)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 3390 602 (by decide +kernel)) (Block.ok.add holds17_21 (Block.ok.part holds17_22 0 772 (by decide +kernel))))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 2118 1875) (Block.part data17_20 0 3390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 2118 1875 (by decide +kernel)) (Block.ok.part holds17_20 0 3390 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_18 920 3072) (Block.part data17_19 0 2118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 920 3072 (by decide +kernel)) (Block.ok.part holds17_19 0 2118 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_16 3658 335) (Block.add data17_17 (Block.part data17_18 0 920)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 3658 335 (by decide +kernel)) (Block.ok.add holds17_17 (Block.ok.part holds17_18 0 920 (by decide +kernel))))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 2331 1661) (Block.part data17_16 0 3658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 2331 1661 (by decide +kernel)) (Block.ok.part holds17_16 0 3658 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 1122 2871) (Block.part data17_15 0 2331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 1122 2871 (by decide +kernel)) (Block.ok.part holds17_15 0 2331 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 3712 280) (Block.add data17_13 (Block.part data17_14 0 1122)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3712 280 (by decide +kernel)) (Block.ok.add holds17_13 (Block.ok.part holds17_14 0 1122 (by decide +kernel))))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 2328 1665) (Block.part data17_12 0 3712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2328 1665 (by decide +kernel)) (Block.ok.part holds17_12 0 3712 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 923 3069) (Block.part data17_11 0 2328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 923 3069 (by decide +kernel)) (Block.ok.part holds17_11 0 2328 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 3723 270) (Block.add data17_9 (Block.part data17_10 0 923)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 3723 270 (by decide +kernel)) (Block.ok.add holds17_9 (Block.ok.part holds17_10 0 923 (by decide +kernel))))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 2370 1622) (Block.part data17_8 0 3723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 2370 1622 (by decide +kernel)) (Block.ok.part holds17_8 0 3723 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 1126 2866) (Block.part data17_7 0 2370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1126 2866 (by decide +kernel)) (Block.ok.part holds17_7 0 2370 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 3946 46) (Block.add data17_5 (Block.part data17_6 0 1126)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 3946 46 (by decide +kernel)) (Block.ok.add holds17_5 (Block.ok.part holds17_6 0 1126 (by decide +kernel))))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 2810 1182) (Block.part data17_4 0 3946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 2810 1182 (by decide +kernel)) (Block.ok.part holds17_4 0 3946 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 1868 2125) (Block.part data17_3 0 2810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 1868 2125 (by decide +kernel)) (Block.ok.part holds17_3 0 2810 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 960 3032) (Block.part data17_2 0 1868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 960 3032 (by decide +kernel)) (Block.ok.part holds17_2 0 1868 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 960))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 960 (by decide +kernel)))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_22 3236 766) data16_23)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 3236 766 (by decide +kernel)) holds16_23)

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_21 2240 1762) (Block.part data16_22 0 3236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 2240 1762 (by decide +kernel)) (Block.ok.part holds16_22 0 3236 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_20 1084 2918) (Block.part data16_21 0 2240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 1084 2918 (by decide +kernel)) (Block.ok.part holds16_21 0 2240 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_18 3889 113) (Block.add data16_19 (Block.part data16_20 0 1084)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 3889 113 (by decide +kernel)) (Block.ok.add holds16_19 (Block.ok.part holds16_20 0 1084 (by decide +kernel))))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_17 2576 1426) (Block.part data16_18 0 3889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 2576 1426 (by decide +kernel)) (Block.ok.part holds16_18 0 3889 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_16 1179 2822) (Block.part data16_17 0 2576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 1179 2822 (by decide +kernel)) (Block.ok.part holds16_17 0 2576 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_14 3850 152) (Block.add data16_15 (Block.part data16_16 0 1179)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 3850 152 (by decide +kernel)) (Block.ok.add holds16_15 (Block.ok.part holds16_16 0 1179 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 2308 1694) (Block.part data16_14 0 3850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 2308 1694 (by decide +kernel)) (Block.ok.part holds16_14 0 3850 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 832 3170) (Block.part data16_13 0 2308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 832 3170 (by decide +kernel)) (Block.ok.part holds16_13 0 2308 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 3275 727) (Block.add data16_11 (Block.part data16_12 0 832)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 3275 727 (by decide +kernel)) (Block.ok.add holds16_11 (Block.ok.part holds16_12 0 832 (by decide +kernel))))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 1603 2399) (Block.part data16_10 0 3275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 1603 2399 (by decide +kernel)) (Block.ok.part holds16_10 0 3275 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 129 3872) (Block.part data16_9 0 1603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 129 3872 (by decide +kernel)) (Block.ok.part holds16_9 0 1603 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 2572 1430) (Block.add data16_7 (Block.part data16_8 0 129)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2572 1430 (by decide +kernel)) (Block.ok.add holds16_7 (Block.ok.part holds16_8 0 129 (by decide +kernel))))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 1146 2856) (Block.part data16_6 0 2572))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 1146 2856 (by decide +kernel)) (Block.ok.part holds16_6 0 2572 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 3591 411) (Block.add data16_4 (Block.part data16_5 0 1146)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 3591 411 (by decide +kernel)) (Block.ok.add holds16_4 (Block.ok.part holds16_5 0 1146 (by decide +kernel))))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2353 1649) (Block.part data16_3 0 3591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2353 1649 (by decide +kernel)) (Block.ok.part holds16_3 0 3591 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1116 2886) (Block.part data16_2 0 2353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1116 2886 (by decide +kernel)) (Block.ok.part holds16_2 0 2353 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1116))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1116 (by decide +kernel)))

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_16 3386 563) data15_17)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 3386 563 (by decide +kernel)) holds15_17)

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_15 2753 1196) (Block.part data15_16 0 3386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 2753 1196 (by decide +kernel)) (Block.ok.part holds15_16 0 3386 (by decide +kernel)))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_14 1909 2039) (Block.part data15_15 0 2753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 1909 2039 (by decide +kernel)) (Block.ok.part holds15_15 0 2753 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_13 843 3106) (Block.part data15_14 0 1909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 843 3106 (by decide +kernel)) (Block.ok.part holds15_14 0 1909 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_11 3678 271) (Block.add data15_12 (Block.part data15_13 0 843)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 3678 271 (by decide +kernel)) (Block.ok.add holds15_12 (Block.ok.part holds15_13 0 843 (by decide +kernel))))
