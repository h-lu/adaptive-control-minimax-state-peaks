module

public import PeakReview.Proofs.Edge16S107S007.Part00013

/-! Terminal root 16. The kernel checks every transition on 166,250 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_23 997 2982) (Block.part data7_24 0 1051))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 997 2982 (by decide +kernel)) (Block.ok.part holds7_24 0 1051 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_22 1034 2945) (Block.part data7_23 0 997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 1034 2945 (by decide +kernel)) (Block.ok.part holds7_23 0 997 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_21 930 3050) (Block.part data7_22 0 1034))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 930 3050 (by decide +kernel)) (Block.ok.part holds7_22 0 1034 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_20 892 3087) (Block.part data7_21 0 930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 892 3087 (by decide +kernel)) (Block.ok.part holds7_21 0 930 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_19 656 3323) (Block.part data7_20 0 892))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 656 3323 (by decide +kernel)) (Block.ok.part holds7_20 0 892 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_18 383 3596) (Block.part data7_19 0 656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 383 3596 (by decide +kernel)) (Block.ok.part holds7_19 0 656 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_17 101 3879) (Block.part data7_18 0 383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 101 3879 (by decide +kernel)) (Block.ok.part holds7_18 0 383 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_16 133 3846) (Block.part data7_17 0 101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 133 3846 (by decide +kernel)) (Block.ok.part holds7_17 0 101 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_15 129 3850) (Block.part data7_16 0 133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 129 3850 (by decide +kernel)) (Block.ok.part holds7_16 0 133 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_14 130 3849) (Block.part data7_15 0 129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 130 3849 (by decide +kernel)) (Block.ok.part holds7_15 0 129 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_13 117 3862) (Block.part data7_14 0 130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 117 3862 (by decide +kernel)) (Block.ok.part holds7_14 0 130 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_12 128 3852) (Block.part data7_13 0 117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 128 3852 (by decide +kernel)) (Block.ok.part holds7_13 0 117 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_11 33 3946) (Block.part data7_12 0 128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 33 3946 (by decide +kernel)) (Block.ok.part holds7_12 0 128 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_9 3956 23) (Block.add data7_10 (Block.part data7_11 0 33)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 3956 23 (by decide +kernel)) (Block.ok.add holds7_10 (Block.ok.part holds7_11 0 33 (by decide +kernel))))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_8 3939 41) (Block.part data7_9 0 3956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 3939 41 (by decide +kernel)) (Block.ok.part holds7_9 0 3956 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_7 3840 139) (Block.part data7_8 0 3939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3840 139 (by decide +kernel)) (Block.ok.part holds7_8 0 3939 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_6 3732 247) (Block.part data7_7 0 3840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 3732 247 (by decide +kernel)) (Block.ok.part holds7_7 0 3840 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_5 3608 371) (Block.part data7_6 0 3732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3608 371 (by decide +kernel)) (Block.ok.part holds7_6 0 3732 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_4 3458 522) (Block.part data7_5 0 3608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3458 522 (by decide +kernel)) (Block.ok.part holds7_5 0 3608 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 3395 584) (Block.part data7_4 0 3458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3395 584 (by decide +kernel)) (Block.ok.part holds7_4 0 3458 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 3482 497) (Block.part data7_3 0 3395))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3482 497 (by decide +kernel)) (Block.ok.part holds7_3 0 3395 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 3597 382) (Block.part data7_2 0 3482))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3597 382 (by decide +kernel)) (Block.ok.part holds7_2 0 3482 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3804 175) (Block.part data7_1 0 3597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3804 175 (by decide +kernel)) (Block.ok.part holds7_1 0 3597 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3804)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3804 (by decide +kernel))

theorem holds5_26 : Block.ok 16 data5_26 :=
  Block.pass (b := (Block.add (Block.part data6_28 3822 151) data6_29)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_28 3822 151 (by decide +kernel)) holds6_29)

theorem holds5_25 : Block.ok 16 data5_25 :=
  Block.pass (b := (Block.add (Block.part data6_27 3592 380) (Block.part data6_28 0 3822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_27 3592 380 (by decide +kernel)) (Block.ok.part holds6_28 0 3822 (by decide +kernel)))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_26 3355 618) (Block.part data6_27 0 3592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_26 3355 618 (by decide +kernel)) (Block.ok.part holds6_27 0 3592 (by decide +kernel)))

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_25 3143 829) (Block.part data6_26 0 3355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 3143 829 (by decide +kernel)) (Block.ok.part holds6_26 0 3355 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_24 2896 1077) (Block.part data6_25 0 3143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 2896 1077 (by decide +kernel)) (Block.ok.part holds6_25 0 3143 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_23 2439 1533) (Block.part data6_24 0 2896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 2439 1533 (by decide +kernel)) (Block.ok.part holds6_24 0 2896 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_22 1864 2109) (Block.part data6_23 0 2439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 1864 2109 (by decide +kernel)) (Block.ok.part holds6_23 0 2439 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_21 1328 2644) (Block.part data6_22 0 1864))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 1328 2644 (by decide +kernel)) (Block.ok.part holds6_22 0 1864 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_20 740 3233) (Block.part data6_21 0 1328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 740 3233 (by decide +kernel)) (Block.ok.part holds6_21 0 1328 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_19 176 3796) (Block.part data6_20 0 740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 176 3796 (by decide +kernel)) (Block.ok.part holds6_20 0 740 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_17 3612 360) (Block.add data6_18 (Block.part data6_19 0 176)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 3612 360 (by decide +kernel)) (Block.ok.add holds6_18 (Block.ok.part holds6_19 0 176 (by decide +kernel))))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_16 3198 775) (Block.part data6_17 0 3612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 3198 775 (by decide +kernel)) (Block.ok.part holds6_17 0 3612 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_15 2843 1129) (Block.part data6_16 0 3198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 2843 1129 (by decide +kernel)) (Block.ok.part holds6_16 0 3198 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_14 2294 1679) (Block.part data6_15 0 2843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 2294 1679 (by decide +kernel)) (Block.ok.part holds6_15 0 2843 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_13 1724 2249) (Block.part data6_14 0 2294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 1724 2249 (by decide +kernel)) (Block.ok.part holds6_14 0 2294 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_12 1241 2731) (Block.part data6_13 0 1724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 1241 2731 (by decide +kernel)) (Block.ok.part holds6_13 0 1724 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_11 940 3033) (Block.part data6_12 0 1241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 940 3033 (by decide +kernel)) (Block.ok.part holds6_12 0 1241 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_10 419 3553) (Block.part data6_11 0 940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 419 3553 (by decide +kernel)) (Block.ok.part holds6_11 0 940 (by decide +kernel)))
