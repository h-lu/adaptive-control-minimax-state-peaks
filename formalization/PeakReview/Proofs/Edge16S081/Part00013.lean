module

public import PeakReview.Proofs.Edge16S081.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,588 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_31 : Block.ok 16 data25_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S002.data0_6 2147 1585) (Block.part Edge16S081S002.data0_7 0 3039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S002.holds0_6 2147 1585 (by decide +kernel)) (Block.ok.part Edge16S081S002.holds0_7 0 3039 (by decide +kernel)))

theorem holds25_30 : Block.ok 16 data25_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S002.data0_5 1235 2496) (Block.part Edge16S081S002.data0_6 0 2147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S002.holds0_5 1235 2496 (by decide +kernel)) (Block.ok.part Edge16S081S002.holds0_6 0 2147 (by decide +kernel)))

theorem holds25_29 : Block.ok 16 data25_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S002.data0_4 443 3288) (Block.part Edge16S081S002.data0_5 0 1235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S002.holds0_4 443 3288 (by decide +kernel)) (Block.ok.part Edge16S081S002.holds0_5 0 1235 (by decide +kernel)))

theorem holds25_28 : Block.ok 16 data25_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S002.data0_2 3521 210) (Block.add Edge16S081S002.data0_3 (Block.part Edge16S081S002.data0_4 0 443)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S002.holds0_2 3521 210 (by decide +kernel)) (Block.ok.add Edge16S081S002.holds0_3 (Block.ok.part Edge16S081S002.holds0_4 0 443 (by decide +kernel))))

theorem holds25_27 : Block.ok 16 data25_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S002.data0_1 3161 570) (Block.part Edge16S081S002.data0_2 0 3521))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S002.holds0_1 3161 570 (by decide +kernel)) (Block.ok.part Edge16S081S002.holds0_2 0 3521 (by decide +kernel)))

theorem holds25_26 : Block.ok 16 data25_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S002.data0_0 2575 1156) (Block.part Edge16S081S002.data0_1 0 3161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S002.holds0_0 2575 1156 (by decide +kernel)) (Block.ok.part Edge16S081S002.holds0_1 0 3161 (by decide +kernel)))

theorem holds25_25 : Block.ok 16 data25_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S001.data0_12 2072 1660) (Block.part Edge16S081S002.data0_0 0 2575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S001.holds0_12 2072 1660 (by decide +kernel)) (Block.ok.part Edge16S081S002.holds0_0 0 2575 (by decide +kernel)))

theorem holds25_24 : Block.ok 16 data25_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S001.data0_11 1628 2103) (Block.part Edge16S081S001.data0_12 0 2072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S001.holds0_11 1628 2103 (by decide +kernel)) (Block.ok.part Edge16S081S001.holds0_12 0 2072 (by decide +kernel)))

theorem holds25_23 : Block.ok 16 data25_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S001.data0_10 1168 2563) (Block.part Edge16S081S001.data0_11 0 1628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S001.holds0_10 1168 2563 (by decide +kernel)) (Block.ok.part Edge16S081S001.holds0_11 0 1628 (by decide +kernel)))

theorem holds25_22 : Block.ok 16 data25_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S001.data0_9 779 2952) (Block.part Edge16S081S001.data0_10 0 1168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S001.holds0_9 779 2952 (by decide +kernel)) (Block.ok.part Edge16S081S001.holds0_10 0 1168 (by decide +kernel)))

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S001.data0_8 291 3440) (Block.part Edge16S081S001.data0_9 0 779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S001.holds0_8 291 3440 (by decide +kernel)) (Block.ok.part Edge16S081S001.holds0_9 0 779 (by decide +kernel)))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S001.data0_6 3681 51) (Block.add Edge16S081S001.data0_7 (Block.part Edge16S081S001.data0_8 0 291)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S001.holds0_6 3681 51 (by decide +kernel)) (Block.ok.add Edge16S081S001.holds0_7 (Block.ok.part Edge16S081S001.holds0_8 0 291 (by decide +kernel))))

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S001.data0_5 3320 411) (Block.part Edge16S081S001.data0_6 0 3681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S001.holds0_5 3320 411 (by decide +kernel)) (Block.ok.part Edge16S081S001.holds0_6 0 3681 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S001.data0_4 2908 823) (Block.part Edge16S081S001.data0_5 0 3320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S001.holds0_4 2908 823 (by decide +kernel)) (Block.ok.part Edge16S081S001.holds0_5 0 3320 (by decide +kernel)))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S001.data0_3 2709 1022) (Block.part Edge16S081S001.data0_4 0 2908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S001.holds0_3 2709 1022 (by decide +kernel)) (Block.ok.part Edge16S081S001.holds0_4 0 2908 (by decide +kernel)))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S001.data0_2 2558 1173) (Block.part Edge16S081S001.data0_3 0 2709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S001.holds0_2 2558 1173 (by decide +kernel)) (Block.ok.part Edge16S081S001.holds0_3 0 2709 (by decide +kernel)))

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S001.data0_1 2253 1478) (Block.part Edge16S081S001.data0_2 0 2558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S001.holds0_1 2253 1478 (by decide +kernel)) (Block.ok.part Edge16S081S001.holds0_2 0 2558 (by decide +kernel)))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S001.data0_0 1934 1797) (Block.part Edge16S081S001.data0_1 0 2253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S001.holds0_0 1934 1797 (by decide +kernel)) (Block.ok.part Edge16S081S001.holds0_1 0 2253 (by decide +kernel)))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S000.data0_12 1506 2226) (Block.part Edge16S081S001.data0_0 0 1934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S000.holds0_12 1506 2226 (by decide +kernel)) (Block.ok.part Edge16S081S001.holds0_0 0 1934 (by decide +kernel)))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S000.data0_11 1235 2496) (Block.part Edge16S081S000.data0_12 0 1506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S000.holds0_11 1235 2496 (by decide +kernel)) (Block.ok.part Edge16S081S000.holds0_12 0 1506 (by decide +kernel)))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S000.data0_10 966 2765) (Block.part Edge16S081S000.data0_11 0 1235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S000.holds0_10 966 2765 (by decide +kernel)) (Block.ok.part Edge16S081S000.holds0_11 0 1235 (by decide +kernel)))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S000.data0_9 709 3022) (Block.part Edge16S081S000.data0_10 0 966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S000.holds0_9 709 3022 (by decide +kernel)) (Block.ok.part Edge16S081S000.holds0_10 0 966 (by decide +kernel)))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S000.data0_8 407 3324) (Block.part Edge16S081S000.data0_9 0 709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S000.holds0_8 407 3324 (by decide +kernel)) (Block.ok.part Edge16S081S000.holds0_9 0 709 (by decide +kernel)))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S000.data0_7 267 3464) (Block.part Edge16S081S000.data0_8 0 407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S000.holds0_7 267 3464 (by decide +kernel)) (Block.ok.part Edge16S081S000.holds0_8 0 407 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S000.data0_6 112 3620) (Block.part Edge16S081S000.data0_7 0 267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S000.holds0_6 112 3620 (by decide +kernel)) (Block.ok.part Edge16S081S000.holds0_7 0 267 (by decide +kernel)))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S000.data0_5 192 3539) (Block.part Edge16S081S000.data0_6 0 112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S000.holds0_5 192 3539 (by decide +kernel)) (Block.ok.part Edge16S081S000.holds0_6 0 112 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S000.data0_4 166 3565) (Block.part Edge16S081S000.data0_5 0 192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S000.holds0_4 166 3565 (by decide +kernel)) (Block.ok.part Edge16S081S000.holds0_5 0 192 (by decide +kernel)))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S000.data0_3 313 3418) (Block.part Edge16S081S000.data0_4 0 166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S000.holds0_3 313 3418 (by decide +kernel)) (Block.ok.part Edge16S081S000.holds0_4 0 166 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S000.data0_2 728 3003) (Block.part Edge16S081S000.data0_3 0 313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S000.holds0_2 728 3003 (by decide +kernel)) (Block.ok.part Edge16S081S000.holds0_3 0 313 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S000.data0_1 1271 2460) (Block.part Edge16S081S000.data0_2 0 728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S000.holds0_1 1271 2460 (by decide +kernel)) (Block.ok.part Edge16S081S000.holds0_2 0 728 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S000.data0_0 2159 1572) (Block.part Edge16S081S000.data0_1 0 1271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S000.holds0_0 2159 1572 (by decide +kernel)) (Block.ok.part Edge16S081S000.holds0_1 0 1271 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part Edge16S081S000.data0_0 0 2159)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S081S000.holds0_0 0 2159 (by decide +kernel))

theorem holds24_61 : Block.ok 16 data24_61 :=
  Block.pass (b := (Block.add (Block.part data25_72 3194 826) data25_73)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_72 3194 826 (by decide +kernel)) holds25_73)

theorem holds24_60 : Block.ok 16 data24_60 :=
  Block.pass (b := (Block.add (Block.part data25_71 2351 1669) (Block.part data25_72 0 3194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_71 2351 1669 (by decide +kernel)) (Block.ok.part holds25_72 0 3194 (by decide +kernel)))

theorem holds24_59 : Block.ok 16 data24_59 :=
  Block.pass (b := (Block.add (Block.part data25_70 1441 2579) (Block.part data25_71 0 2351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_70 1441 2579 (by decide +kernel)) (Block.ok.part holds25_71 0 2351 (by decide +kernel)))

theorem holds24_58 : Block.ok 16 data24_58 :=
  Block.pass (b := (Block.add (Block.part data25_69 583 3437) (Block.part data25_70 0 1441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_69 583 3437 (by decide +kernel)) (Block.ok.part holds25_70 0 1441 (by decide +kernel)))

theorem holds24_57 : Block.ok 16 data24_57 :=
  Block.pass (b := (Block.add (Block.part data25_67 3762 258) (Block.add data25_68 (Block.part data25_69 0 583)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_67 3762 258 (by decide +kernel)) (Block.ok.add holds25_68 (Block.ok.part holds25_69 0 583 (by decide +kernel))))

theorem holds24_56 : Block.ok 16 data24_56 :=
  Block.pass (b := (Block.add (Block.part data25_66 2749 1271) (Block.part data25_67 0 3762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_66 2749 1271 (by decide +kernel)) (Block.ok.part holds25_67 0 3762 (by decide +kernel)))

theorem holds24_55 : Block.ok 16 data24_55 :=
  Block.pass (b := (Block.add (Block.part data25_65 1610 2410) (Block.part data25_66 0 2749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_65 1610 2410 (by decide +kernel)) (Block.ok.part holds25_66 0 2749 (by decide +kernel)))

theorem holds24_54 : Block.ok 16 data24_54 :=
  Block.pass (b := (Block.add (Block.part data25_64 684 3336) (Block.part data25_65 0 1610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_64 684 3336 (by decide +kernel)) (Block.ok.part holds25_65 0 1610 (by decide +kernel)))

theorem holds24_53 : Block.ok 16 data24_53 :=
  Block.pass (b := (Block.add (Block.part data25_62 3812 208) (Block.add data25_63 (Block.part data25_64 0 684)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_62 3812 208 (by decide +kernel)) (Block.ok.add holds25_63 (Block.ok.part holds25_64 0 684 (by decide +kernel))))

theorem holds24_52 : Block.ok 16 data24_52 :=
  Block.pass (b := (Block.add (Block.part data25_61 2810 1210) (Block.part data25_62 0 3812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_61 2810 1210 (by decide +kernel)) (Block.ok.part holds25_62 0 3812 (by decide +kernel)))
