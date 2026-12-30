module

public import PeakReview.Proofs.Edge16S110S008.Part00020

/-! Terminal root 16. The kernel checks every transition on 165,788 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_14 3224 790) (Block.part data8_15 0 2777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 3224 790 (by decide +kernel)) (Block.ok.part holds8_15 0 2777 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_13 3627 387) (Block.part data8_14 0 3224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 3627 387 (by decide +kernel)) (Block.ok.part holds8_14 0 3224 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_12 3939 75) (Block.part data8_13 0 3627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 3939 75 (by decide +kernel)) (Block.ok.part holds8_13 0 3627 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.part data8_12 145 3794)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_12 145 3794 (by decide +kernel))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_11 554 3460) (Block.part data8_12 0 145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 554 3460 (by decide +kernel)) (Block.ok.part holds8_12 0 145 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_10 765 3249) (Block.part data8_11 0 554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 765 3249 (by decide +kernel)) (Block.ok.part holds8_11 0 554 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_9 1021 2993) (Block.part data8_10 0 765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 1021 2993 (by decide +kernel)) (Block.ok.part holds8_10 0 765 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_8 1293 2721) (Block.part data8_9 0 1021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 1293 2721 (by decide +kernel)) (Block.ok.part holds8_9 0 1021 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_7 1613 2401) (Block.part data8_8 0 1293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 1613 2401 (by decide +kernel)) (Block.ok.part holds8_8 0 1293 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_6 2012 2002) (Block.part data8_7 0 1613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2012 2002 (by decide +kernel)) (Block.ok.part holds8_7 0 1613 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_5 2327 1687) (Block.part data8_6 0 2012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2327 1687 (by decide +kernel)) (Block.ok.part holds8_6 0 2012 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_4 2621 1393) (Block.part data8_5 0 2327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 2621 1393 (by decide +kernel)) (Block.ok.part holds8_5 0 2327 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 2880 1134) (Block.part data8_4 0 2621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2880 1134 (by decide +kernel)) (Block.ok.part holds8_4 0 2621 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 3075 939) (Block.part data8_3 0 2880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 3075 939 (by decide +kernel)) (Block.ok.part holds8_3 0 2880 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 3308 706) (Block.part data8_2 0 3075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3308 706 (by decide +kernel)) (Block.ok.part holds8_2 0 3075 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3659 355) (Block.part data8_1 0 3308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3659 355 (by decide +kernel)) (Block.ok.part holds8_1 0 3308 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3659)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3659 (by decide +kernel))

theorem holds6_36 : Block.ok 16 data6_36 :=
  Block.pass (b := (Block.part data7_38 69 3864)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_38 69 3864 (by decide +kernel))

theorem holds6_35 : Block.ok 16 data6_35 :=
  Block.pass (b := (Block.add (Block.part data7_36 3886 47) (Block.add data7_37 (Block.part data7_38 0 69)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_36 3886 47 (by decide +kernel)) (Block.ok.add holds7_37 (Block.ok.part holds7_38 0 69 (by decide +kernel))))

theorem holds6_34 : Block.ok 16 data6_34 :=
  Block.pass (b := (Block.add (Block.part data7_35 3642 291) (Block.part data7_36 0 3886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_35 3642 291 (by decide +kernel)) (Block.ok.part holds7_36 0 3886 (by decide +kernel)))

theorem holds6_33 : Block.ok 16 data6_33 :=
  Block.pass (b := (Block.add (Block.part data7_34 3532 401) (Block.part data7_35 0 3642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_34 3532 401 (by decide +kernel)) (Block.ok.part holds7_35 0 3642 (by decide +kernel)))

theorem holds6_32 : Block.ok 16 data6_32 :=
  Block.pass (b := (Block.add (Block.part data7_33 3275 658) (Block.part data7_34 0 3532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_33 3275 658 (by decide +kernel)) (Block.ok.part holds7_34 0 3532 (by decide +kernel)))

theorem holds6_31 : Block.ok 16 data6_31 :=
  Block.pass (b := (Block.add (Block.part data7_32 3152 780) (Block.part data7_33 0 3275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_32 3152 780 (by decide +kernel)) (Block.ok.part holds7_33 0 3275 (by decide +kernel)))

theorem holds6_30 : Block.ok 16 data6_30 :=
  Block.pass (b := (Block.add (Block.part data7_31 2882 1051) (Block.part data7_32 0 3152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_31 2882 1051 (by decide +kernel)) (Block.ok.part holds7_32 0 3152 (by decide +kernel)))

theorem holds6_29 : Block.ok 16 data6_29 :=
  Block.pass (b := (Block.add (Block.part data7_30 2511 1422) (Block.part data7_31 0 2882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_30 2511 1422 (by decide +kernel)) (Block.ok.part holds7_31 0 2882 (by decide +kernel)))

theorem holds6_28 : Block.ok 16 data6_28 :=
  Block.pass (b := (Block.add (Block.part data7_29 2186 1747) (Block.part data7_30 0 2511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_29 2186 1747 (by decide +kernel)) (Block.ok.part holds7_30 0 2511 (by decide +kernel)))

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.add (Block.part data7_28 1940 1993) (Block.part data7_29 0 2186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_28 1940 1993 (by decide +kernel)) (Block.ok.part holds7_29 0 2186 (by decide +kernel)))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_27 1775 2158) (Block.part data7_28 0 1940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_27 1775 2158 (by decide +kernel)) (Block.ok.part holds7_28 0 1940 (by decide +kernel)))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_26 1616 2316) (Block.part data7_27 0 1775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_26 1616 2316 (by decide +kernel)) (Block.ok.part holds7_27 0 1775 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_25 1475 2458) (Block.part data7_26 0 1616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 1475 2458 (by decide +kernel)) (Block.ok.part holds7_26 0 1616 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_24 1272 2661) (Block.part data7_25 0 1475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 1272 2661 (by decide +kernel)) (Block.ok.part holds7_25 0 1475 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_23 1159 2774) (Block.part data7_24 0 1272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 1159 2774 (by decide +kernel)) (Block.ok.part holds7_24 0 1272 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_22 1098 2835) (Block.part data7_23 0 1159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 1098 2835 (by decide +kernel)) (Block.ok.part holds7_23 0 1159 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_21 956 2977) (Block.part data7_22 0 1098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 956 2977 (by decide +kernel)) (Block.ok.part holds7_22 0 1098 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_20 851 3082) (Block.part data7_21 0 956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 851 3082 (by decide +kernel)) (Block.ok.part holds7_21 0 956 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_19 869 3063) (Block.part data7_20 0 851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 869 3063 (by decide +kernel)) (Block.ok.part holds7_20 0 851 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_18 826 3107) (Block.part data7_19 0 869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 826 3107 (by decide +kernel)) (Block.ok.part holds7_19 0 869 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_17 875 3058) (Block.part data7_18 0 826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 875 3058 (by decide +kernel)) (Block.ok.part holds7_18 0 826 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_16 720 3213) (Block.part data7_17 0 875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 720 3213 (by decide +kernel)) (Block.ok.part holds7_17 0 875 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_15 619 3314) (Block.part data7_16 0 720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 619 3314 (by decide +kernel)) (Block.ok.part holds7_16 0 720 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_14 414 3519) (Block.part data7_15 0 619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 414 3519 (by decide +kernel)) (Block.ok.part holds7_15 0 619 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_13 203 3729) (Block.part data7_14 0 414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 203 3729 (by decide +kernel)) (Block.ok.part holds7_14 0 414 (by decide +kernel)))
