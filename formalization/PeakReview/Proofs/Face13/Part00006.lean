module

public import PeakReview.Proofs.LaneFace
public import PeakReview.Proofs.Face13.Data

/-! Terminal root 13. The kernel checks every transition on 158,018 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face13
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 13 := .inl (by decide)

theorem holds42_0 : Block.ok 13 data42_0 :=
  Block.pass (b := Block.empty) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds41_0 : Block.ok 13 data41_0 :=
  Block.pass (b := data42_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds42_0

theorem holds40_0 : Block.ok 13 data40_0 :=
  Block.pass (b := data41_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds41_0

theorem holds39_0 : Block.ok 13 data39_0 :=
  Block.pass (b := data40_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds40_0

theorem holds38_0 : Block.ok 13 data38_0 :=
  Block.pass (b := data39_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds39_0

theorem holds37_0 : Block.ok 13 data37_0 :=
  Block.pass (b := data38_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds38_0

theorem holds36_0 : Block.ok 13 data36_0 :=
  Block.pass (b := data37_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds37_0

theorem holds35_0 : Block.ok 13 data35_0 :=
  Block.pass (b := data36_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds36_0

theorem holds34_1 : Block.ok 13 data34_1 :=
  Block.pass (b := (Block.part data35_0 1881 1692)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_0 1881 1692 (by decide +kernel))

theorem holds34_0 : Block.ok 13 data34_0 :=
  Block.pass (b := (Block.part data35_0 0 1881)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_0 0 1881 (by decide +kernel))

theorem holds33_1 : Block.ok 13 data33_1 :=
  Block.pass (b := (Block.part data34_1 119 1883)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_1 119 1883 (by decide +kernel))

theorem holds33_0 : Block.ok 13 data33_0 :=
  Block.pass (b := (Block.add data34_0 (Block.part data34_1 0 119))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add holds34_0 (Block.ok.part holds34_1 0 119 (by decide +kernel)))

theorem holds32_1 : Block.ok 13 data32_1 :=
  Block.pass (b := (Block.part data33_1 231 2158)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds33_1 231 2158 (by decide +kernel))

theorem holds32_0 : Block.ok 13 data32_0 :=
  Block.pass (b := (Block.add data33_0 (Block.part data33_1 0 231))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add holds33_0 (Block.ok.part holds33_1 0 231 (by decide +kernel)))

theorem holds31_2 : Block.ok 13 data31_2 :=
  Block.pass (b := (Block.part data32_1 1289 1711)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_1 1289 1711 (by decide +kernel))

theorem holds31_1 : Block.ok 13 data31_1 :=
  Block.pass (b := (Block.add (Block.part data32_0 2098 902) (Block.part data32_1 0 1289))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_0 2098 902 (by decide +kernel)) (Block.ok.part holds32_1 0 1289 (by decide +kernel)))

theorem holds31_0 : Block.ok 13 data31_0 :=
  Block.pass (b := (Block.part data32_0 0 2098)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_0 0 2098 (by decide +kernel))

theorem holds30_3 : Block.ok 13 data30_3 :=
  Block.pass (b := (Block.part data31_2 834 1810)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_2 834 1810 (by decide +kernel))

theorem holds30_2 : Block.ok 13 data30_2 :=
  Block.pass (b := (Block.add (Block.part data31_1 1424 1219) (Block.part data31_2 0 834))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_1 1424 1219 (by decide +kernel)) (Block.ok.part holds31_2 0 834 (by decide +kernel)))

theorem holds30_1 : Block.ok 13 data30_1 :=
  Block.pass (b := (Block.add (Block.part data31_0 2022 621) (Block.part data31_1 0 1424))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_0 2022 621 (by decide +kernel)) (Block.ok.part holds31_1 0 1424 (by decide +kernel)))

theorem holds30_0 : Block.ok 13 data30_0 :=
  Block.pass (b := (Block.part data31_0 0 2022)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 0 2022 (by decide +kernel))

theorem holds29_4 : Block.ok 13 data29_4 :=
  Block.pass (b := (Block.part data30_3 481 2292)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_3 481 2292 (by decide +kernel))

theorem holds29_3 : Block.ok 13 data29_3 :=
  Block.pass (b := (Block.add (Block.part data30_2 841 1932) (Block.part data30_3 0 481))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_2 841 1932 (by decide +kernel)) (Block.ok.part holds30_3 0 481 (by decide +kernel)))

theorem holds29_2 : Block.ok 13 data29_2 :=
  Block.pass (b := (Block.add (Block.part data30_1 1372 1401) (Block.part data30_2 0 841))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_1 1372 1401 (by decide +kernel)) (Block.ok.part holds30_2 0 841 (by decide +kernel)))

theorem holds29_1 : Block.ok 13 data29_1 :=
  Block.pass (b := (Block.add (Block.part data30_0 2194 579) (Block.part data30_1 0 1372))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_0 2194 579 (by decide +kernel)) (Block.ok.part holds30_1 0 1372 (by decide +kernel)))

theorem holds29_0 : Block.ok 13 data29_0 :=
  Block.pass (b := (Block.part data30_0 0 2194)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 0 2194 (by decide +kernel))

theorem holds28_5 : Block.ok 13 data28_5 :=
  Block.pass (b := (Block.part data29_4 582 2583)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_4 582 2583 (by decide +kernel))

theorem holds28_4 : Block.ok 13 data28_4 :=
  Block.pass (b := (Block.add (Block.part data29_3 1030 2134) (Block.part data29_4 0 582))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_3 1030 2134 (by decide +kernel)) (Block.ok.part holds29_4 0 582 (by decide +kernel)))

theorem holds28_3 : Block.ok 13 data28_3 :=
  Block.pass (b := (Block.add (Block.part data29_2 1511 1653) (Block.part data29_3 0 1030))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_2 1511 1653 (by decide +kernel)) (Block.ok.part holds29_3 0 1030 (by decide +kernel)))

theorem holds28_2 : Block.ok 13 data28_2 :=
  Block.pass (b := (Block.add (Block.part data29_1 2101 1063) (Block.part data29_2 0 1511))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_1 2101 1063 (by decide +kernel)) (Block.ok.part holds29_2 0 1511 (by decide +kernel)))

theorem holds28_1 : Block.ok 13 data28_1 :=
  Block.pass (b := (Block.add (Block.part data29_0 2706 458) (Block.part data29_1 0 2101))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_0 2706 458 (by decide +kernel)) (Block.ok.part holds29_1 0 2101 (by decide +kernel)))

theorem holds28_0 : Block.ok 13 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 2706)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 2706 (by decide +kernel))

theorem holds27_5 : Block.ok 13 data27_5 :=
  Block.pass (b := (Block.part data28_5 311 2923)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_5 311 2923 (by decide +kernel))

theorem holds27_4 : Block.ok 13 data27_4 :=
  Block.pass (b := (Block.add (Block.part data28_4 313 2921) (Block.part data28_5 0 311))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_4 313 2921 (by decide +kernel)) (Block.ok.part holds28_5 0 311 (by decide +kernel)))

theorem holds27_3 : Block.ok 13 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_3 286 2947) (Block.part data28_4 0 313))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_3 286 2947 (by decide +kernel)) (Block.ok.part holds28_4 0 313 (by decide +kernel)))

theorem holds27_2 : Block.ok 13 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_2 157 3077) (Block.part data28_3 0 286))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 157 3077 (by decide +kernel)) (Block.ok.part holds28_3 0 286 (by decide +kernel)))

theorem holds27_1 : Block.ok 13 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_1 51 3183) (Block.part data28_2 0 157))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 51 3183 (by decide +kernel)) (Block.ok.part holds28_2 0 157 (by decide +kernel)))

theorem holds27_0 : Block.ok 13 data27_0 :=
  Block.pass (b := (Block.add data28_0 (Block.part data28_1 0 51))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add holds28_0 (Block.ok.part holds28_1 0 51 (by decide +kernel)))

theorem holds26_5 : Block.ok 13 data26_5 :=
  Block.pass (b := (Block.part data27_5 112 3234)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_5 112 3234 (by decide +kernel))

theorem holds26_4 : Block.ok 13 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_4 65 3281) (Block.part data27_5 0 112))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 65 3281 (by decide +kernel)) (Block.ok.part holds27_5 0 112 (by decide +kernel)))

theorem holds26_3 : Block.ok 13 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_3 26 3320) (Block.part data27_4 0 65))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 26 3320 (by decide +kernel)) (Block.ok.part holds27_4 0 65 (by decide +kernel)))

theorem holds26_2 : Block.ok 13 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_2 9 3337) (Block.part data27_3 0 26))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 9 3337 (by decide +kernel)) (Block.ok.part holds27_3 0 26 (by decide +kernel)))

theorem holds26_1 : Block.ok 13 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_1 22 3324) (Block.part data27_2 0 9))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 22 3324 (by decide +kernel)) (Block.ok.part holds27_2 0 9 (by decide +kernel)))

theorem holds26_0 : Block.ok 13 data26_0 :=
  Block.pass (b := (Block.add data27_0 (Block.part data27_1 0 22))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add holds27_0 (Block.ok.part holds27_1 0 22 (by decide +kernel)))

theorem holds25_4 : Block.ok 13 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_4 2546 544) data26_5)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 2546 544 (by decide +kernel)) holds26_5)

theorem holds25_3 : Block.ok 13 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_3 2061 1029) (Block.part data26_4 0 2546))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 2061 1029 (by decide +kernel)) (Block.ok.part holds26_4 0 2546 (by decide +kernel)))

theorem holds25_2 : Block.ok 13 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_2 1562 1528) (Block.part data26_3 0 2061))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 1562 1528 (by decide +kernel)) (Block.ok.part holds26_3 0 2061 (by decide +kernel)))

theorem holds25_1 : Block.ok 13 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_1 860 2230) (Block.part data26_2 0 1562))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 860 2230 (by decide +kernel)) (Block.ok.part holds26_2 0 1562 (by decide +kernel)))

theorem holds25_0 : Block.ok 13 data25_0 :=
  Block.pass (b := (Block.add data26_0 (Block.part data26_1 0 860))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add holds26_0 (Block.ok.part holds26_1 0 860 (by decide +kernel)))

theorem holds24_4 : Block.ok 13 data24_4 :=
  Block.pass (b := (Block.part data25_4 51 3175)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_4 51 3175 (by decide +kernel))

theorem holds24_3 : Block.ok 13 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_3 211 3014) (Block.part data25_4 0 51))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 211 3014 (by decide +kernel)) (Block.ok.part holds25_4 0 51 (by decide +kernel)))

theorem holds24_2 : Block.ok 13 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_2 285 2941) (Block.part data25_3 0 211))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 285 2941 (by decide +kernel)) (Block.ok.part holds25_3 0 211 (by decide +kernel)))

theorem holds24_1 : Block.ok 13 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_1 150 3075) (Block.part data25_2 0 285))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 150 3075 (by decide +kernel)) (Block.ok.part holds25_2 0 285 (by decide +kernel)))

theorem holds24_0 : Block.ok 13 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 150))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 150 (by decide +kernel)))

theorem holds23_4 : Block.ok 13 data23_4 :=
  Block.pass (b := (Block.part data24_4 30 2913)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_4 30 2913 (by decide +kernel))

theorem holds23_3 : Block.ok 13 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_3 44 2899) (Block.part data24_4 0 30))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 44 2899 (by decide +kernel)) (Block.ok.part holds24_4 0 30 (by decide +kernel)))

theorem holds23_2 : Block.ok 13 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 2913 30) (Block.add data24_2 (Block.part data24_3 0 44)))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 2913 30 (by decide +kernel)) (Block.ok.add holds24_2 (Block.ok.part holds24_3 0 44 (by decide +kernel))))
