module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Press14.Data

/-! Terminal root 14. The kernel checks every transition on 164,408 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press14
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 14 := .inl (by decide)

theorem holds40_0 : Block.ok 14 data40_0 :=
  Block.pass (b := Block.empty) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds39_0 : Block.ok 14 data39_0 :=
  Block.pass (b := data40_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds40_0

theorem holds38_1 : Block.ok 14 data38_1 :=
  Block.pass (b := (Block.part data39_0 650 475)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_0 650 475 (by decide +kernel))

theorem holds38_0 : Block.ok 14 data38_0 :=
  Block.pass (b := (Block.part data39_0 0 650)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_0 0 650 (by decide +kernel))

theorem holds37_2 : Block.ok 14 data37_2 :=
  Block.pass (b := (Block.part data38_1 849 1430)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_1 849 1430 (by decide +kernel))

theorem holds37_1 : Block.ok 14 data37_1 :=
  Block.pass (b := (Block.add (Block.part data38_0 1401 878) (Block.part data38_1 0 849))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_0 1401 878 (by decide +kernel)) (Block.ok.part holds38_1 0 849 (by decide +kernel)))

theorem holds37_0 : Block.ok 14 data37_0 :=
  Block.pass (b := (Block.part data38_0 0 1401)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_0 0 1401 (by decide +kernel))

theorem holds36_3 : Block.ok 14 data36_3 :=
  Block.pass (b := (Block.part data37_2 1095 1934)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_2 1095 1934 (by decide +kernel))

theorem holds36_2 : Block.ok 14 data36_2 :=
  Block.pass (b := (Block.add (Block.part data37_1 1764 1265) (Block.part data37_2 0 1095))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_1 1764 1265 (by decide +kernel)) (Block.ok.part holds37_2 0 1095 (by decide +kernel)))

theorem holds36_1 : Block.ok 14 data36_1 :=
  Block.pass (b := (Block.add (Block.part data37_0 2247 782) (Block.part data37_1 0 1764))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_0 2247 782 (by decide +kernel)) (Block.ok.part holds37_1 0 1764 (by decide +kernel)))

theorem holds36_0 : Block.ok 14 data36_0 :=
  Block.pass (b := (Block.part data37_0 0 2247)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_0 0 2247 (by decide +kernel))

theorem holds35_3 : Block.ok 14 data35_3 :=
  Block.pass (b := (Block.part data36_3 247 2956)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_3 247 2956 (by decide +kernel))

theorem holds35_2 : Block.ok 14 data35_2 :=
  Block.pass (b := (Block.add (Block.part data36_2 63 3140) (Block.part data36_3 0 247))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_2 63 3140 (by decide +kernel)) (Block.ok.part holds36_3 0 247 (by decide +kernel)))

theorem holds35_1 : Block.ok 14 data35_1 :=
  Block.pass (b := (Block.add (Block.part data36_0 3028 175) (Block.add data36_1 (Block.part data36_2 0 63)))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_0 3028 175 (by decide +kernel)) (Block.ok.add holds36_1 (Block.ok.part holds36_2 0 63 (by decide +kernel))))

theorem holds35_0 : Block.ok 14 data35_0 :=
  Block.pass (b := (Block.part data36_0 0 3028)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_0 0 3028 (by decide +kernel))

theorem holds34_4 : Block.ok 14 data34_4 :=
  Block.pass (b := (Block.part data35_3 1339 2745)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_3 1339 2745 (by decide +kernel))

theorem holds34_3 : Block.ok 14 data34_3 :=
  Block.pass (b := (Block.add (Block.part data35_2 2109 1975) (Block.part data35_3 0 1339))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_2 2109 1975 (by decide +kernel)) (Block.ok.part holds35_3 0 1339 (by decide +kernel)))

theorem holds34_2 : Block.ok 14 data34_2 :=
  Block.pass (b := (Block.add (Block.part data35_1 2771 1313) (Block.part data35_2 0 2109))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_1 2771 1313 (by decide +kernel)) (Block.ok.part holds35_2 0 2109 (by decide +kernel)))

theorem holds34_1 : Block.ok 14 data34_1 :=
  Block.pass (b := (Block.add (Block.part data35_0 3384 700) (Block.part data35_1 0 2771))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_0 3384 700 (by decide +kernel)) (Block.ok.part holds35_1 0 2771 (by decide +kernel)))

theorem holds34_0 : Block.ok 14 data34_0 :=
  Block.pass (b := (Block.part data35_0 0 3384)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_0 0 3384 (by decide +kernel))

theorem holds33_4 : Block.ok 14 data33_4 :=
  Block.pass (b := (Block.part data34_4 622 2801)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_4 622 2801 (by decide +kernel))

theorem holds33_3 : Block.ok 14 data33_3 :=
  Block.pass (b := (Block.add (Block.part data34_3 647 2775) (Block.part data34_4 0 622))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_3 647 2775 (by decide +kernel)) (Block.ok.part holds34_4 0 622 (by decide +kernel)))

theorem holds33_2 : Block.ok 14 data33_2 :=
  Block.pass (b := (Block.add (Block.part data34_2 371 3052) (Block.part data34_3 0 647))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_2 371 3052 (by decide +kernel)) (Block.ok.part holds34_3 0 647 (by decide +kernel)))

theorem holds33_1 : Block.ok 14 data33_1 :=
  Block.pass (b := (Block.add (Block.part data34_1 55 3367) (Block.part data34_2 0 371))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_1 55 3367 (by decide +kernel)) (Block.ok.part holds34_2 0 371 (by decide +kernel)))

theorem holds33_0 : Block.ok 14 data33_0 :=
  Block.pass (b := (Block.add data34_0 (Block.part data34_1 0 55))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add holds34_0 (Block.ok.part holds34_1 0 55 (by decide +kernel)))

theorem holds32_4 : Block.ok 14 data32_4 :=
  Block.pass (b := (Block.part data33_4 498 3035)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds33_4 498 3035 (by decide +kernel))

theorem holds32_3 : Block.ok 14 data32_3 :=
  Block.pass (b := (Block.add (Block.part data33_3 681 2852) (Block.part data33_4 0 498))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_3 681 2852 (by decide +kernel)) (Block.ok.part holds33_4 0 498 (by decide +kernel)))

theorem holds32_2 : Block.ok 14 data32_2 :=
  Block.pass (b := (Block.add (Block.part data33_2 448 3085) (Block.part data33_3 0 681))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_2 448 3085 (by decide +kernel)) (Block.ok.part holds33_3 0 681 (by decide +kernel)))

theorem holds32_1 : Block.ok 14 data32_1 :=
  Block.pass (b := (Block.add (Block.part data33_1 188 3345) (Block.part data33_2 0 448))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_1 188 3345 (by decide +kernel)) (Block.ok.part holds33_2 0 448 (by decide +kernel)))

theorem holds32_0 : Block.ok 14 data32_0 :=
  Block.pass (b := (Block.add data33_0 (Block.part data33_1 0 188))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add holds33_0 (Block.ok.part holds33_1 0 188 (by decide +kernel)))

theorem holds31_5 : Block.ok 14 data31_5 :=
  Block.pass (b := (Block.part data32_4 1067 2929)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_4 1067 2929 (by decide +kernel))

theorem holds31_4 : Block.ok 14 data31_4 :=
  Block.pass (b := (Block.add (Block.part data32_3 1929 2066) (Block.part data32_4 0 1067))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_3 1929 2066 (by decide +kernel)) (Block.ok.part holds32_4 0 1067 (by decide +kernel)))

theorem holds31_3 : Block.ok 14 data31_3 :=
  Block.pass (b := (Block.add (Block.part data32_2 2457 1539) (Block.part data32_3 0 1929))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_2 2457 1539 (by decide +kernel)) (Block.ok.part holds32_3 0 1929 (by decide +kernel)))

theorem holds31_2 : Block.ok 14 data31_2 :=
  Block.pass (b := (Block.add (Block.part data32_1 2942 1053) (Block.part data32_2 0 2457))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_1 2942 1053 (by decide +kernel)) (Block.ok.part holds32_2 0 2457 (by decide +kernel)))

theorem holds31_1 : Block.ok 14 data31_1 :=
  Block.pass (b := (Block.add (Block.part data32_0 3546 449) (Block.part data32_1 0 2942))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_0 3546 449 (by decide +kernel)) (Block.ok.part holds32_1 0 2942 (by decide +kernel)))

theorem holds31_0 : Block.ok 14 data31_0 :=
  Block.pass (b := (Block.part data32_0 0 3546)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_0 0 3546 (by decide +kernel))

theorem holds30_6 : Block.ok 14 data30_6 :=
  Block.pass (b := (Block.part data31_5 719 3293)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_5 719 3293 (by decide +kernel))

theorem holds30_5 : Block.ok 14 data30_5 :=
  Block.pass (b := (Block.add (Block.part data31_4 1351 2661) (Block.part data31_5 0 719))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_4 1351 2661 (by decide +kernel)) (Block.ok.part holds31_5 0 719 (by decide +kernel)))

theorem holds30_4 : Block.ok 14 data30_4 :=
  Block.pass (b := (Block.add (Block.part data31_3 1921 2091) (Block.part data31_4 0 1351))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_3 1921 2091 (by decide +kernel)) (Block.ok.part holds31_4 0 1351 (by decide +kernel)))

theorem holds30_3 : Block.ok 14 data30_3 :=
  Block.pass (b := (Block.add (Block.part data31_2 2574 1438) (Block.part data31_3 0 1921))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_2 2574 1438 (by decide +kernel)) (Block.ok.part holds31_3 0 1921 (by decide +kernel)))

theorem holds30_2 : Block.ok 14 data30_2 :=
  Block.pass (b := (Block.add (Block.part data31_1 3185 827) (Block.part data31_2 0 2574))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_1 3185 827 (by decide +kernel)) (Block.ok.part holds31_2 0 2574 (by decide +kernel)))

theorem holds30_1 : Block.ok 14 data30_1 :=
  Block.pass (b := (Block.add (Block.part data31_0 3682 330) (Block.part data31_1 0 3185))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_0 3682 330 (by decide +kernel)) (Block.ok.part holds31_1 0 3185 (by decide +kernel)))

theorem holds30_0 : Block.ok 14 data30_0 :=
  Block.pass (b := (Block.part data31_0 0 3682)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 0 3682 (by decide +kernel))

theorem holds29_6 : Block.ok 14 data29_6 :=
  Block.pass (b := (Block.part data30_6 197 3608)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_6 197 3608 (by decide +kernel))

theorem holds29_5 : Block.ok 14 data29_5 :=
  Block.pass (b := (Block.add (Block.part data30_5 329 3475) (Block.part data30_6 0 197))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_5 329 3475 (by decide +kernel)) (Block.ok.part holds30_6 0 197 (by decide +kernel)))

theorem holds29_4 : Block.ok 14 data29_4 :=
  Block.pass (b := (Block.add (Block.part data30_4 444 3360) (Block.part data30_5 0 329))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_4 444 3360 (by decide +kernel)) (Block.ok.part holds30_5 0 329 (by decide +kernel)))

theorem holds29_3 : Block.ok 14 data29_3 :=
  Block.pass (b := (Block.add (Block.part data30_3 552 3253) (Block.part data30_4 0 444))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_3 552 3253 (by decide +kernel)) (Block.ok.part holds30_4 0 444 (by decide +kernel)))
