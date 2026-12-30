module

public import PeakReview.Proofs.Edge16S020.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,093 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S002.data0_6 3534 218) (Block.part Edge16S020S002.data0_7 0 3693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S002.holds0_6 3534 218 (by decide +kernel)) (Block.ok.part Edge16S020S002.holds0_7 0 3693 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S002.data0_5 3371 380) (Block.part Edge16S020S002.data0_6 0 3534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S002.holds0_5 3371 380 (by decide +kernel)) (Block.ok.part Edge16S020S002.holds0_6 0 3534 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S002.data0_4 3218 533) (Block.part Edge16S020S002.data0_5 0 3371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S002.holds0_4 3218 533 (by decide +kernel)) (Block.ok.part Edge16S020S002.holds0_5 0 3371 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S002.data0_3 3086 665) (Block.part Edge16S020S002.data0_4 0 3218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S002.holds0_3 3086 665 (by decide +kernel)) (Block.ok.part Edge16S020S002.holds0_4 0 3218 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S002.data0_2 2840 911) (Block.part Edge16S020S002.data0_3 0 3086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S002.holds0_2 2840 911 (by decide +kernel)) (Block.ok.part Edge16S020S002.holds0_3 0 3086 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S002.data0_1 2632 1119) (Block.part Edge16S020S002.data0_2 0 2840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S002.holds0_1 2632 1119 (by decide +kernel)) (Block.ok.part Edge16S020S002.holds0_2 0 2840 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S002.data0_0 2355 1396) (Block.part Edge16S020S002.data0_1 0 2632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S002.holds0_0 2355 1396 (by decide +kernel)) (Block.ok.part Edge16S020S002.holds0_1 0 2632 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S001.data0_12 2268 1484) (Block.part Edge16S020S002.data0_0 0 2355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S001.holds0_12 2268 1484 (by decide +kernel)) (Block.ok.part Edge16S020S002.holds0_0 0 2355 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S001.data0_11 2186 1565) (Block.part Edge16S020S001.data0_12 0 2268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S001.holds0_11 2186 1565 (by decide +kernel)) (Block.ok.part Edge16S020S001.holds0_12 0 2268 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S001.data0_10 1996 1755) (Block.part Edge16S020S001.data0_11 0 2186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S001.holds0_10 1996 1755 (by decide +kernel)) (Block.ok.part Edge16S020S001.holds0_11 0 2186 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S001.data0_9 1798 1953) (Block.part Edge16S020S001.data0_10 0 1996))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S001.holds0_9 1798 1953 (by decide +kernel)) (Block.ok.part Edge16S020S001.holds0_10 0 1996 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S001.data0_8 1657 2094) (Block.part Edge16S020S001.data0_9 0 1798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S001.holds0_8 1657 2094 (by decide +kernel)) (Block.ok.part Edge16S020S001.holds0_9 0 1798 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S001.data0_7 1409 2342) (Block.part Edge16S020S001.data0_8 0 1657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S001.holds0_7 1409 2342 (by decide +kernel)) (Block.ok.part Edge16S020S001.holds0_8 0 1657 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S001.data0_6 1059 2692) (Block.part Edge16S020S001.data0_7 0 1409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S001.holds0_6 1059 2692 (by decide +kernel)) (Block.ok.part Edge16S020S001.holds0_7 0 1409 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S001.data0_5 761 2990) (Block.part Edge16S020S001.data0_6 0 1059))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S001.holds0_5 761 2990 (by decide +kernel)) (Block.ok.part Edge16S020S001.holds0_6 0 1059 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S001.data0_4 463 3288) (Block.part Edge16S020S001.data0_5 0 761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S001.holds0_4 463 3288 (by decide +kernel)) (Block.ok.part Edge16S020S001.holds0_5 0 761 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S001.data0_3 145 3606) (Block.part Edge16S020S001.data0_4 0 463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S001.holds0_3 145 3606 (by decide +kernel)) (Block.ok.part Edge16S020S001.holds0_4 0 463 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S001.data0_1 3556 195) (Block.add Edge16S020S001.data0_2 (Block.part Edge16S020S001.data0_3 0 145)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S001.holds0_1 3556 195 (by decide +kernel)) (Block.ok.add Edge16S020S001.holds0_2 (Block.ok.part Edge16S020S001.holds0_3 0 145 (by decide +kernel))))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S001.data0_0 3384 367) (Block.part Edge16S020S001.data0_1 0 3556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S001.holds0_0 3384 367 (by decide +kernel)) (Block.ok.part Edge16S020S001.holds0_1 0 3556 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S000.data0_12 3127 625) (Block.part Edge16S020S001.data0_0 0 3384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S000.holds0_12 3127 625 (by decide +kernel)) (Block.ok.part Edge16S020S001.holds0_0 0 3384 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S000.data0_11 2913 838) (Block.part Edge16S020S000.data0_12 0 3127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S000.holds0_11 2913 838 (by decide +kernel)) (Block.ok.part Edge16S020S000.holds0_12 0 3127 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S000.data0_10 2709 1042) (Block.part Edge16S020S000.data0_11 0 2913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S000.holds0_10 2709 1042 (by decide +kernel)) (Block.ok.part Edge16S020S000.holds0_11 0 2913 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S000.data0_9 2495 1256) (Block.part Edge16S020S000.data0_10 0 2709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S000.holds0_9 2495 1256 (by decide +kernel)) (Block.ok.part Edge16S020S000.holds0_10 0 2709 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S000.data0_8 2281 1470) (Block.part Edge16S020S000.data0_9 0 2495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S000.holds0_8 2281 1470 (by decide +kernel)) (Block.ok.part Edge16S020S000.holds0_9 0 2495 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S000.data0_7 2021 1730) (Block.part Edge16S020S000.data0_8 0 2281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S000.holds0_7 2021 1730 (by decide +kernel)) (Block.ok.part Edge16S020S000.holds0_8 0 2281 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S000.data0_6 1739 2012) (Block.part Edge16S020S000.data0_7 0 2021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S000.holds0_6 1739 2012 (by decide +kernel)) (Block.ok.part Edge16S020S000.holds0_7 0 2021 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S000.data0_5 1544 2207) (Block.part Edge16S020S000.data0_6 0 1739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S000.holds0_5 1544 2207 (by decide +kernel)) (Block.ok.part Edge16S020S000.holds0_6 0 1739 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S000.data0_4 1225 2526) (Block.part Edge16S020S000.data0_5 0 1544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S000.holds0_4 1225 2526 (by decide +kernel)) (Block.ok.part Edge16S020S000.holds0_5 0 1544 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S000.data0_3 922 2829) (Block.part Edge16S020S000.data0_4 0 1225))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S000.holds0_3 922 2829 (by decide +kernel)) (Block.ok.part Edge16S020S000.holds0_4 0 1225 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S000.data0_2 617 3134) (Block.part Edge16S020S000.data0_3 0 922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S000.holds0_2 617 3134 (by decide +kernel)) (Block.ok.part Edge16S020S000.holds0_3 0 922 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S000.data0_1 349 3402) (Block.part Edge16S020S000.data0_2 0 617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S000.holds0_1 349 3402 (by decide +kernel)) (Block.ok.part Edge16S020S000.holds0_2 0 617 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.add Edge16S020S000.data0_0 (Block.part Edge16S020S000.data0_1 0 349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add Edge16S020S000.holds0_0 (Block.ok.part Edge16S020S000.holds0_1 0 349 (by decide +kernel)))

theorem holds21_79 : Block.ok 16 data21_79 :=
  Block.pass (b := (Block.part data22_73 1098 2909)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_73 1098 2909 (by decide +kernel))

theorem holds21_78 : Block.ok 16 data21_78 :=
  Block.pass (b := (Block.add (Block.part data22_72 1998 2008) (Block.part data22_73 0 1098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_72 1998 2008 (by decide +kernel)) (Block.ok.part holds22_73 0 1098 (by decide +kernel)))

theorem holds21_77 : Block.ok 16 data21_77 :=
  Block.pass (b := (Block.add (Block.part data22_71 2673 1333) (Block.part data22_72 0 1998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_71 2673 1333 (by decide +kernel)) (Block.ok.part holds22_72 0 1998 (by decide +kernel)))

theorem holds21_76 : Block.ok 16 data21_76 :=
  Block.pass (b := (Block.add (Block.part data22_70 3298 708) (Block.part data22_71 0 2673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_70 3298 708 (by decide +kernel)) (Block.ok.part holds22_71 0 2673 (by decide +kernel)))

theorem holds21_75 : Block.ok 16 data21_75 :=
  Block.pass (b := (Block.add (Block.part data22_69 3941 66) (Block.part data22_70 0 3298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_69 3941 66 (by decide +kernel)) (Block.ok.part holds22_70 0 3298 (by decide +kernel)))

theorem holds21_74 : Block.ok 16 data21_74 :=
  Block.pass (b := (Block.part data22_69 490 3451)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_69 490 3451 (by decide +kernel))

theorem holds21_73 : Block.ok 16 data21_73 :=
  Block.pass (b := (Block.add (Block.part data22_68 1036 2970) (Block.part data22_69 0 490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_68 1036 2970 (by decide +kernel)) (Block.ok.part holds22_69 0 490 (by decide +kernel)))

theorem holds21_72 : Block.ok 16 data21_72 :=
  Block.pass (b := (Block.add (Block.part data22_67 1502 2504) (Block.part data22_68 0 1036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_67 1502 2504 (by decide +kernel)) (Block.ok.part holds22_68 0 1036 (by decide +kernel)))

theorem holds21_71 : Block.ok 16 data21_71 :=
  Block.pass (b := (Block.add (Block.part data22_66 1807 2199) (Block.part data22_67 0 1502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_66 1807 2199 (by decide +kernel)) (Block.ok.part holds22_67 0 1502 (by decide +kernel)))

theorem holds21_70 : Block.ok 16 data21_70 :=
  Block.pass (b := (Block.add (Block.part data22_65 2187 1819) (Block.part data22_66 0 1807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_65 2187 1819 (by decide +kernel)) (Block.ok.part holds22_66 0 1807 (by decide +kernel)))
