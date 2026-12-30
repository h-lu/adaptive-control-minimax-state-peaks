module

public import PeakReview.Proofs.Edge20S006.Part00055

/-! Terminal root 20. The kernel checks every transition on 163,889 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds10_9 : Block.ok 20 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_8 3125 855) (Block.part data11_9 0 2818))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 3125 855 (by decide +kernel)) (Block.ok.part holds11_9 0 2818 (by decide +kernel)))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_7 3314 667) (Block.part data11_8 0 3125))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 3314 667 (by decide +kernel)) (Block.ok.part holds11_8 0 3125 (by decide +kernel)))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_6 3484 496) (Block.part data11_7 0 3314))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 3484 496 (by decide +kernel)) (Block.ok.part holds11_7 0 3314 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_5 3607 374) (Block.part data11_6 0 3484))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 3607 374 (by decide +kernel)) (Block.ok.part holds11_6 0 3484 (by decide +kernel)))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_4 3609 371) (Block.part data11_5 0 3607))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 3609 371 (by decide +kernel)) (Block.ok.part holds11_5 0 3607 (by decide +kernel)))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_3 3896 85) (Block.part data11_4 0 3609))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3896 85 (by decide +kernel)) (Block.ok.part holds11_4 0 3609 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.part data11_3 20 3876)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 20 3876 (by decide +kernel))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_2 108 3872) (Block.part data11_3 0 20))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 108 3872 (by decide +kernel)) (Block.ok.part holds11_3 0 20 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_1 99 3882) (Block.part data11_2 0 108))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 99 3882 (by decide +kernel)) (Block.ok.part holds11_2 0 108 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 99))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 99 (by decide +kernel)))

theorem holds9_15 : Block.ok 20 data9_15 :=
  Block.pass (b := (Block.part data10_15 78 3831)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_15 78 3831 (by decide +kernel))

theorem holds9_14 : Block.ok 20 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_14 90 3818) (Block.part data10_15 0 78))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 90 3818 (by decide +kernel)) (Block.ok.part holds10_15 0 78 (by decide +kernel)))

theorem holds9_13 : Block.ok 20 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_13 310 3599) (Block.part data10_14 0 90))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 310 3599 (by decide +kernel)) (Block.ok.part holds10_14 0 90 (by decide +kernel)))

theorem holds9_12 : Block.ok 20 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_12 419 3489) (Block.part data10_13 0 310))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 419 3489 (by decide +kernel)) (Block.ok.part holds10_13 0 310 (by decide +kernel)))

theorem holds9_11 : Block.ok 20 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_11 514 3395) (Block.part data10_12 0 419))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 514 3395 (by decide +kernel)) (Block.ok.part holds10_12 0 419 (by decide +kernel)))

theorem holds9_10 : Block.ok 20 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_10 661 3247) (Block.part data10_11 0 514))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 661 3247 (by decide +kernel)) (Block.ok.part holds10_11 0 514 (by decide +kernel)))

theorem holds9_9 : Block.ok 20 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_9 677 3232) (Block.part data10_10 0 661))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 677 3232 (by decide +kernel)) (Block.ok.part holds10_10 0 661 (by decide +kernel)))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_8 578 3330) (Block.part data10_9 0 677))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 578 3330 (by decide +kernel)) (Block.ok.part holds10_9 0 677 (by decide +kernel)))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_7 525 3384) (Block.part data10_8 0 578))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 525 3384 (by decide +kernel)) (Block.ok.part holds10_8 0 578 (by decide +kernel)))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_6 452 3456) (Block.part data10_7 0 525))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 452 3456 (by decide +kernel)) (Block.ok.part holds10_7 0 525 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_5 320 3589) (Block.part data10_6 0 452))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 320 3589 (by decide +kernel)) (Block.ok.part holds10_6 0 452 (by decide +kernel)))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_4 415 3493) (Block.part data10_5 0 320))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 415 3493 (by decide +kernel)) (Block.ok.part holds10_5 0 320 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 331 3578) (Block.part data10_4 0 415))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 331 3578 (by decide +kernel)) (Block.ok.part holds10_4 0 415 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 211 3697) (Block.part data10_3 0 331))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 211 3697 (by decide +kernel)) (Block.ok.part holds10_3 0 331 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 113 3796) (Block.part data10_2 0 211))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 113 3796 (by decide +kernel)) (Block.ok.part holds10_2 0 211 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 113))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 113 (by decide +kernel)))

theorem holds8_12 : Block.ok 20 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_14 2982 836) data9_15)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 2982 836 (by decide +kernel)) holds9_15)

theorem holds8_11 : Block.ok 20 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_13 2127 1691) (Block.part data9_14 0 2982))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 2127 1691 (by decide +kernel)) (Block.ok.part holds9_14 0 2982 (by decide +kernel)))

theorem holds8_10 : Block.ok 20 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_12 1355 2463) (Block.part data9_13 0 2127))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 1355 2463 (by decide +kernel)) (Block.ok.part holds9_13 0 2127 (by decide +kernel)))

theorem holds8_9 : Block.ok 20 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_11 581 3237) (Block.part data9_12 0 1355))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 581 3237 (by decide +kernel)) (Block.ok.part holds9_12 0 1355 (by decide +kernel)))

theorem holds8_8 : Block.ok 20 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_9 3593 225) (Block.add data9_10 (Block.part data9_11 0 581)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 3593 225 (by decide +kernel)) (Block.ok.add holds9_10 (Block.ok.part holds9_11 0 581 (by decide +kernel))))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_8 2681 1137) (Block.part data9_9 0 3593))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 2681 1137 (by decide +kernel)) (Block.ok.part holds9_9 0 3593 (by decide +kernel)))

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_7 1853 1965) (Block.part data9_8 0 2681))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 1853 1965 (by decide +kernel)) (Block.ok.part holds9_8 0 2681 (by decide +kernel)))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_6 874 2944) (Block.part data9_7 0 1853))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 874 2944 (by decide +kernel)) (Block.ok.part holds9_7 0 1853 (by decide +kernel)))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_4 3594 224) (Block.add data9_5 (Block.part data9_6 0 874)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3594 224 (by decide +kernel)) (Block.ok.add holds9_5 (Block.ok.part holds9_6 0 874 (by decide +kernel))))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 2736 1082) (Block.part data9_4 0 3594))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2736 1082 (by decide +kernel)) (Block.ok.part holds9_4 0 3594 (by decide +kernel)))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 1799 2019) (Block.part data9_3 0 2736))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1799 2019 (by decide +kernel)) (Block.ok.part holds9_3 0 2736 (by decide +kernel)))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 916 2902) (Block.part data9_2 0 1799))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 916 2902 (by decide +kernel)) (Block.ok.part holds9_2 0 1799 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 916))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 916 (by decide +kernel)))

theorem holds7_9 : Block.ok 20 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_11 2960 1051) data8_12)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 2960 1051 (by decide +kernel)) holds8_12)

theorem holds7_8 : Block.ok 20 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_10 1854 2156) (Block.part data8_11 0 2960))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 1854 2156 (by decide +kernel)) (Block.ok.part holds8_11 0 2960 (by decide +kernel)))

theorem holds7_7 : Block.ok 20 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_9 778 3233) (Block.part data8_10 0 1854))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 778 3233 (by decide +kernel)) (Block.ok.part holds8_10 0 1854 (by decide +kernel)))
