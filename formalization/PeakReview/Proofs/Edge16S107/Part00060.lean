module

public import PeakReview.Proofs.Edge16S107.Part00053

/-! Terminal root 16. The kernel checks every transition on 167,816 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_37 979 3050) (Block.part data19_38 0 2268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 979 3050 (by decide +kernel)) (Block.ok.part holds19_38 0 2268 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_35 3750 279) (Block.add data19_36 (Block.part data19_37 0 979)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 3750 279 (by decide +kernel)) (Block.ok.add holds19_36 (Block.ok.part holds19_37 0 979 (by decide +kernel))))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_34 2544 1484) (Block.part data19_35 0 3750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 2544 1484 (by decide +kernel)) (Block.ok.part holds19_35 0 3750 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_33 1336 2693) (Block.part data19_34 0 2544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 1336 2693 (by decide +kernel)) (Block.ok.part holds19_34 0 2544 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_32 122 3907) (Block.part data19_33 0 1336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 122 3907 (by decide +kernel)) (Block.ok.part holds19_33 0 1336 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_30 2918 1111) (Block.add data19_31 (Block.part data19_32 0 122)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 2918 1111 (by decide +kernel)) (Block.ok.add holds19_31 (Block.ok.part holds19_32 0 122 (by decide +kernel))))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_29 1644 2385) (Block.part data19_30 0 2918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 1644 2385 (by decide +kernel)) (Block.ok.part holds19_30 0 2918 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_28 381 3647) (Block.part data19_29 0 1644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 381 3647 (by decide +kernel)) (Block.ok.part holds19_29 0 1644 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_26 3152 877) (Block.add data19_27 (Block.part data19_28 0 381)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 3152 877 (by decide +kernel)) (Block.ok.add holds19_27 (Block.ok.part holds19_28 0 381 (by decide +kernel))))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_25 1718 2311) (Block.part data19_26 0 3152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 1718 2311 (by decide +kernel)) (Block.ok.part holds19_26 0 3152 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_24 349 3680) (Block.part data19_25 0 1718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 349 3680 (by decide +kernel)) (Block.ok.part holds19_25 0 1718 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_22 3130 898) (Block.add data19_23 (Block.part data19_24 0 349)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 3130 898 (by decide +kernel)) (Block.ok.add holds19_23 (Block.ok.part holds19_24 0 349 (by decide +kernel))))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_21 1993 2036) (Block.part data19_22 0 3130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 1993 2036 (by decide +kernel)) (Block.ok.part holds19_22 0 3130 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_20 907 3122) (Block.part data19_21 0 1993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 907 3122 (by decide +kernel)) (Block.ok.part holds19_21 0 1993 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_18 3812 217) (Block.add data19_19 (Block.part data19_20 0 907)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 3812 217 (by decide +kernel)) (Block.ok.add holds19_19 (Block.ok.part holds19_20 0 907 (by decide +kernel))))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_17 2644 1384) (Block.part data19_18 0 3812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 2644 1384 (by decide +kernel)) (Block.ok.part holds19_18 0 3812 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_16 1496 2533) (Block.part data19_17 0 2644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 1496 2533 (by decide +kernel)) (Block.ok.part holds19_17 0 2644 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_15 336 3693) (Block.part data19_16 0 1496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 336 3693 (by decide +kernel)) (Block.ok.part holds19_16 0 1496 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_13 3108 921) (Block.add data19_14 (Block.part data19_15 0 336)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 3108 921 (by decide +kernel)) (Block.ok.add holds19_14 (Block.ok.part holds19_15 0 336 (by decide +kernel))))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_12 1984 2045) (Block.part data19_13 0 3108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 1984 2045 (by decide +kernel)) (Block.ok.part holds19_13 0 3108 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_11 674 3354) (Block.part data19_12 0 1984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 674 3354 (by decide +kernel)) (Block.ok.part holds19_12 0 1984 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_9 3775 254) (Block.add data19_10 (Block.part data19_11 0 674)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 3775 254 (by decide +kernel)) (Block.ok.add holds19_10 (Block.ok.part holds19_11 0 674 (by decide +kernel))))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_8 2800 1229) (Block.part data19_9 0 3775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 2800 1229 (by decide +kernel)) (Block.ok.part holds19_9 0 3775 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_7 1813 2216) (Block.part data19_8 0 2800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 1813 2216 (by decide +kernel)) (Block.ok.part holds19_8 0 2800 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_6 710 3319) (Block.part data19_7 0 1813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 710 3319 (by decide +kernel)) (Block.ok.part holds19_7 0 1813 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 3624 405) (Block.add data19_5 (Block.part data19_6 0 710)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3624 405 (by decide +kernel)) (Block.ok.add holds19_5 (Block.ok.part holds19_6 0 710 (by decide +kernel))))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 2608 1421) (Block.part data19_4 0 3624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2608 1421 (by decide +kernel)) (Block.ok.part holds19_4 0 3624 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 1752 2277) (Block.part data19_3 0 2608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1752 2277 (by decide +kernel)) (Block.ok.part holds19_3 0 2608 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 821 3208) (Block.part data19_2 0 1752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 821 3208 (by decide +kernel)) (Block.ok.part holds19_2 0 1752 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 821 (by decide +kernel)))

theorem holds17_68 : Block.ok 16 data17_68 :=
  Block.pass (b := (Block.add (Block.part data18_91 2838 1154) data18_92)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_91 2838 1154 (by decide +kernel)) holds18_92)

theorem holds17_67 : Block.ok 16 data17_67 :=
  Block.pass (b := (Block.add (Block.part data18_90 1594 2397) (Block.part data18_91 0 2838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_90 1594 2397 (by decide +kernel)) (Block.ok.part holds18_91 0 2838 (by decide +kernel)))

theorem holds17_66 : Block.ok 16 data17_66 :=
  Block.pass (b := (Block.add (Block.part data18_89 274 3718) (Block.part data18_90 0 1594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_89 274 3718 (by decide +kernel)) (Block.ok.part holds18_90 0 1594 (by decide +kernel)))

theorem holds17_65 : Block.ok 16 data17_65 :=
  Block.pass (b := (Block.add (Block.part data18_87 2978 1014) (Block.add data18_88 (Block.part data18_89 0 274)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_87 2978 1014 (by decide +kernel)) (Block.ok.add holds18_88 (Block.ok.part holds18_89 0 274 (by decide +kernel))))

theorem holds17_64 : Block.ok 16 data17_64 :=
  Block.pass (b := (Block.add (Block.part data18_86 1645 2346) (Block.part data18_87 0 2978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_86 1645 2346 (by decide +kernel)) (Block.ok.part holds18_87 0 2978 (by decide +kernel)))

theorem holds17_63 : Block.ok 16 data17_63 :=
  Block.pass (b := (Block.add (Block.part data18_85 249 3743) (Block.part data18_86 0 1645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_85 249 3743 (by decide +kernel)) (Block.ok.part holds18_86 0 1645 (by decide +kernel)))

theorem holds17_62 : Block.ok 16 data17_62 :=
  Block.pass (b := (Block.add (Block.part data18_83 2802 1189) (Block.add data18_84 (Block.part data18_85 0 249)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_83 2802 1189 (by decide +kernel)) (Block.ok.add holds18_84 (Block.ok.part holds18_85 0 249 (by decide +kernel))))

theorem holds17_61 : Block.ok 16 data17_61 :=
  Block.pass (b := (Block.add (Block.part data18_82 1311 2681) (Block.part data18_83 0 2802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_82 1311 2681 (by decide +kernel)) (Block.ok.part holds18_83 0 2802 (by decide +kernel)))

theorem holds17_60 : Block.ok 16 data17_60 :=
  Block.pass (b := (Block.add (Block.part data18_80 3796 196) (Block.add data18_81 (Block.part data18_82 0 1311)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_80 3796 196 (by decide +kernel)) (Block.ok.add holds18_81 (Block.ok.part holds18_82 0 1311 (by decide +kernel))))

theorem holds17_59 : Block.ok 16 data17_59 :=
  Block.pass (b := (Block.add (Block.part data18_79 2317 1674) (Block.part data18_80 0 3796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_79 2317 1674 (by decide +kernel)) (Block.ok.part holds18_80 0 3796 (by decide +kernel)))

theorem holds17_58 : Block.ok 16 data17_58 :=
  Block.pass (b := (Block.add (Block.part data18_78 882 3110) (Block.part data18_79 0 2317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_78 882 3110 (by decide +kernel)) (Block.ok.part holds18_79 0 2317 (by decide +kernel)))

theorem holds17_57 : Block.ok 16 data17_57 :=
  Block.pass (b := (Block.add (Block.part data18_76 3509 482) (Block.add data18_77 (Block.part data18_78 0 882)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_76 3509 482 (by decide +kernel)) (Block.ok.add holds18_77 (Block.ok.part holds18_78 0 882 (by decide +kernel))))
