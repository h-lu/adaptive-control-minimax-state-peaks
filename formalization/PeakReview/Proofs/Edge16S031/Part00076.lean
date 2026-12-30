module

public import PeakReview.Proofs.Edge16S031.Part00069

/-! Terminal root 16. The kernel checks every transition on 164,963 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1274 (by decide +kernel)))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_32 2631 1398) data17_33)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 2631 1398 (by decide +kernel)) holds17_33)

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_31 1163 2866) (Block.part data17_32 0 2631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 1163 2866 (by decide +kernel)) (Block.ok.part holds17_32 0 2631 (by decide +kernel)))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_29 3932 96) (Block.add data17_30 (Block.part data17_31 0 1163)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 3932 96 (by decide +kernel)) (Block.ok.add holds17_30 (Block.ok.part holds17_31 0 1163 (by decide +kernel))))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_28 2618 1411) (Block.part data17_29 0 3932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 2618 1411 (by decide +kernel)) (Block.ok.part holds17_29 0 3932 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_27 1301 2728) (Block.part data17_28 0 2618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 1301 2728 (by decide +kernel)) (Block.ok.part holds17_28 0 2618 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_26 22 4007) (Block.part data17_27 0 1301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 22 4007 (by decide +kernel)) (Block.ok.part holds17_27 0 1301 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_24 2812 1217) (Block.add data17_25 (Block.part data17_26 0 22)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 2812 1217 (by decide +kernel)) (Block.ok.add holds17_25 (Block.ok.part holds17_26 0 22 (by decide +kernel))))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_23 1678 2351) (Block.part data17_24 0 2812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 1678 2351 (by decide +kernel)) (Block.ok.part holds17_24 0 2812 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_22 490 3539) (Block.part data17_23 0 1678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 490 3539 (by decide +kernel)) (Block.ok.part holds17_23 0 1678 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_20 3411 618) (Block.add data17_21 (Block.part data17_22 0 490)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 3411 618 (by decide +kernel)) (Block.ok.add holds17_21 (Block.ok.part holds17_22 0 490 (by decide +kernel))))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_19 2290 1739) (Block.part data17_20 0 3411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 2290 1739 (by decide +kernel)) (Block.ok.part holds17_20 0 3411 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_18 1170 2859) (Block.part data17_19 0 2290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 1170 2859 (by decide +kernel)) (Block.ok.part holds17_19 0 2290 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_17 174 3854) (Block.part data17_18 0 1170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 174 3854 (by decide +kernel)) (Block.ok.part holds17_18 0 1170 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_15 3402 627) (Block.add data17_16 (Block.part data17_17 0 174)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 3402 627 (by decide +kernel)) (Block.ok.add holds17_16 (Block.ok.part holds17_17 0 174 (by decide +kernel))))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_14 2601 1428) (Block.part data17_15 0 3402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 2601 1428 (by decide +kernel)) (Block.ok.part holds17_15 0 3402 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_13 1605 2424) (Block.part data17_14 0 2601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 1605 2424 (by decide +kernel)) (Block.ok.part holds17_14 0 2601 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 769 3259) (Block.part data17_13 0 1605))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 769 3259 (by decide +kernel)) (Block.ok.part holds17_13 0 1605 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_10 3889 140) (Block.add data17_11 (Block.part data17_12 0 769)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 3889 140 (by decide +kernel)) (Block.ok.add holds17_11 (Block.ok.part holds17_12 0 769 (by decide +kernel))))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 3144 885) (Block.part data17_10 0 3889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 3144 885 (by decide +kernel)) (Block.ok.part holds17_10 0 3889 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 2425 1603) (Block.part data17_9 0 3144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 2425 1603 (by decide +kernel)) (Block.ok.part holds17_9 0 3144 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 1648 2381) (Block.part data17_8 0 2425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1648 2381 (by decide +kernel)) (Block.ok.part holds17_8 0 2425 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 971 3058) (Block.part data17_7 0 1648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 971 3058 (by decide +kernel)) (Block.ok.part holds17_7 0 1648 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 87 3942) (Block.part data17_6 0 971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 87 3942 (by decide +kernel)) (Block.ok.part holds17_6 0 971 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3175 854) (Block.add data17_4 (Block.part data17_5 0 87)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3175 854 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 87 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2170 1859) (Block.part data17_3 0 3175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2170 1859 (by decide +kernel)) (Block.ok.part holds17_3 0 3175 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1216 2813) (Block.part data17_2 0 2170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1216 2813 (by decide +kernel)) (Block.ok.part holds17_2 0 2170 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1216 (by decide +kernel)))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_25 1997 1933) data16_26)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 1997 1933 (by decide +kernel)) holds16_26)

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_24 149 3781) (Block.part data16_25 0 1997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 149 3781 (by decide +kernel)) (Block.ok.part holds16_25 0 1997 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_22 2293 1637) (Block.add data16_23 (Block.part data16_24 0 149)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 2293 1637 (by decide +kernel)) (Block.ok.add holds16_23 (Block.ok.part holds16_24 0 149 (by decide +kernel))))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_21 536 3394) (Block.part data16_22 0 2293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 536 3394 (by decide +kernel)) (Block.ok.part holds16_22 0 2293 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_19 2786 1144) (Block.add data16_20 (Block.part data16_21 0 536)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 2786 1144 (by decide +kernel)) (Block.ok.add holds16_20 (Block.ok.part holds16_21 0 536 (by decide +kernel))))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_18 1107 2823) (Block.part data16_19 0 2786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 1107 2823 (by decide +kernel)) (Block.ok.part holds16_19 0 2786 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_16 3526 403) (Block.add data16_17 (Block.part data16_18 0 1107)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 3526 403 (by decide +kernel)) (Block.ok.add holds16_17 (Block.ok.part holds16_18 0 1107 (by decide +kernel))))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_15 1952 1978) (Block.part data16_16 0 3526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 1952 1978 (by decide +kernel)) (Block.ok.part holds16_16 0 3526 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_14 225 3705) (Block.part data16_15 0 1952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 225 3705 (by decide +kernel)) (Block.ok.part holds16_15 0 1952 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 2550 1380) (Block.add data16_13 (Block.part data16_14 0 225)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 2550 1380 (by decide +kernel)) (Block.ok.add holds16_13 (Block.ok.part holds16_14 0 225 (by decide +kernel))))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 1006 2924) (Block.part data16_12 0 2550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1006 2924 (by decide +kernel)) (Block.ok.part holds16_12 0 2550 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 3246 684) (Block.add data16_10 (Block.part data16_11 0 1006)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 3246 684 (by decide +kernel)) (Block.ok.add holds16_10 (Block.ok.part holds16_11 0 1006 (by decide +kernel))))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 1733 2197) (Block.part data16_9 0 3246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 1733 2197 (by decide +kernel)) (Block.ok.part holds16_9 0 3246 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_7 204 3726) (Block.part data16_8 0 1733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 204 3726 (by decide +kernel)) (Block.ok.part holds16_8 0 1733 (by decide +kernel)))
