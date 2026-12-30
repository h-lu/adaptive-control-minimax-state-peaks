module

public import PeakReview.Proofs.Press22.Part00092

/-! Terminal root 22. The kernel checks every transition on 146,121 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds29_15 : Block.ok 22 data29_15 :=
  Block.pass (b := (Block.add (Block.part data30_14 3229 812) (Block.part data30_15 0 3227))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_14 3229 812 (by decide +kernel)) (Block.ok.part holds30_15 0 3227 (by decide +kernel)))

theorem holds29_14 : Block.ok 22 data29_14 :=
  Block.pass (b := (Block.add (Block.part data30_13 3193 849) (Block.part data30_14 0 3229))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_13 3193 849 (by decide +kernel)) (Block.ok.part holds30_14 0 3229 (by decide +kernel)))

theorem holds29_13 : Block.ok 22 data29_13 :=
  Block.pass (b := (Block.add (Block.part data30_12 3110 931) (Block.part data30_13 0 3193))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_12 3110 931 (by decide +kernel)) (Block.ok.part holds30_13 0 3193 (by decide +kernel)))

theorem holds29_12 : Block.ok 22 data29_12 :=
  Block.pass (b := (Block.add (Block.part data30_11 2955 1087) (Block.part data30_12 0 3110))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_11 2955 1087 (by decide +kernel)) (Block.ok.part holds30_12 0 3110 (by decide +kernel)))

theorem holds29_11 : Block.ok 22 data29_11 :=
  Block.pass (b := (Block.add (Block.part data30_10 2945 1096) (Block.part data30_11 0 2955))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_10 2945 1096 (by decide +kernel)) (Block.ok.part holds30_11 0 2955 (by decide +kernel)))

theorem holds29_10 : Block.ok 22 data29_10 :=
  Block.pass (b := (Block.add (Block.part data30_9 2900 1141) (Block.part data30_10 0 2945))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_9 2900 1141 (by decide +kernel)) (Block.ok.part holds30_10 0 2945 (by decide +kernel)))

theorem holds29_9 : Block.ok 22 data29_9 :=
  Block.pass (b := (Block.add (Block.part data30_8 2761 1281) (Block.part data30_9 0 2900))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_8 2761 1281 (by decide +kernel)) (Block.ok.part holds30_9 0 2900 (by decide +kernel)))

theorem holds29_8 : Block.ok 22 data29_8 :=
  Block.pass (b := (Block.add (Block.part data30_7 2610 1431) (Block.part data30_8 0 2761))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_7 2610 1431 (by decide +kernel)) (Block.ok.part holds30_8 0 2761 (by decide +kernel)))

theorem holds29_7 : Block.ok 22 data29_7 :=
  Block.pass (b := (Block.add (Block.part data30_6 2678 1363) (Block.part data30_7 0 2610))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_6 2678 1363 (by decide +kernel)) (Block.ok.part holds30_7 0 2610 (by decide +kernel)))

theorem holds29_6 : Block.ok 22 data29_6 :=
  Block.pass (b := (Block.add (Block.part data30_5 2713 1329) (Block.part data30_6 0 2678))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_5 2713 1329 (by decide +kernel)) (Block.ok.part holds30_6 0 2678 (by decide +kernel)))

theorem holds29_5 : Block.ok 22 data29_5 :=
  Block.pass (b := (Block.add (Block.part data30_4 2706 1335) (Block.part data30_5 0 2713))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_4 2706 1335 (by decide +kernel)) (Block.ok.part holds30_5 0 2713 (by decide +kernel)))

theorem holds29_4 : Block.ok 22 data29_4 :=
  Block.pass (b := (Block.add (Block.part data30_3 2903 1138) (Block.part data30_4 0 2706))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_3 2903 1138 (by decide +kernel)) (Block.ok.part holds30_4 0 2706 (by decide +kernel)))

theorem holds29_3 : Block.ok 22 data29_3 :=
  Block.pass (b := (Block.add (Block.part data30_2 3132 910) (Block.part data30_3 0 2903))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_2 3132 910 (by decide +kernel)) (Block.ok.part holds30_3 0 2903 (by decide +kernel)))

theorem holds29_2 : Block.ok 22 data29_2 :=
  Block.pass (b := (Block.add (Block.part data30_1 3289 752) (Block.part data30_2 0 3132))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_1 3289 752 (by decide +kernel)) (Block.ok.part holds30_2 0 3132 (by decide +kernel)))

theorem holds29_1 : Block.ok 22 data29_1 :=
  Block.pass (b := (Block.add (Block.part data30_0 3565 476) (Block.part data30_1 0 3289))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_0 3565 476 (by decide +kernel)) (Block.ok.part holds30_1 0 3289 (by decide +kernel)))

theorem holds29_0 : Block.ok 22 data29_0 :=
  Block.pass (b := (Block.part data30_0 0 3565)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 0 3565 (by decide +kernel))

theorem holds28_66 : Block.ok 22 data28_66 :=
  Block.pass (b := (Block.part data29_69 559 3494)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_69 559 3494 (by decide +kernel))

theorem holds28_65 : Block.ok 22 data28_65 :=
  Block.pass (b := (Block.add (Block.part data29_68 813 3240) (Block.part data29_69 0 559))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_68 813 3240 (by decide +kernel)) (Block.ok.part holds29_69 0 559 (by decide +kernel)))

theorem holds28_64 : Block.ok 22 data28_64 :=
  Block.pass (b := (Block.add (Block.part data29_67 952 3100) (Block.part data29_68 0 813))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_67 952 3100 (by decide +kernel)) (Block.ok.part holds29_68 0 813 (by decide +kernel)))

theorem holds28_63 : Block.ok 22 data28_63 :=
  Block.pass (b := (Block.add (Block.part data29_66 962 3091) (Block.part data29_67 0 952))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_66 962 3091 (by decide +kernel)) (Block.ok.part holds29_67 0 952 (by decide +kernel)))

theorem holds28_62 : Block.ok 22 data28_62 :=
  Block.pass (b := (Block.add (Block.part data29_65 823 3229) (Block.part data29_66 0 962))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_65 823 3229 (by decide +kernel)) (Block.ok.part holds29_66 0 962 (by decide +kernel)))

theorem holds28_61 : Block.ok 22 data28_61 :=
  Block.pass (b := (Block.add (Block.part data29_64 550 3503) (Block.part data29_65 0 823))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_64 550 3503 (by decide +kernel)) (Block.ok.part holds29_65 0 823 (by decide +kernel)))

theorem holds28_60 : Block.ok 22 data28_60 :=
  Block.pass (b := (Block.add (Block.part data29_63 329 3723) (Block.part data29_64 0 550))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_63 329 3723 (by decide +kernel)) (Block.ok.part holds29_64 0 550 (by decide +kernel)))

theorem holds28_59 : Block.ok 22 data28_59 :=
  Block.pass (b := (Block.add (Block.part data29_62 60 3993) (Block.part data29_63 0 329))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_62 60 3993 (by decide +kernel)) (Block.ok.part holds29_63 0 329 (by decide +kernel)))

theorem holds28_58 : Block.ok 22 data28_58 :=
  Block.pass (b := (Block.add (Block.part data29_60 3817 236) (Block.add data29_61 (Block.part data29_62 0 60)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_60 3817 236 (by decide +kernel)) (Block.ok.add holds29_61 (Block.ok.part holds29_62 0 60 (by decide +kernel))))

theorem holds28_57 : Block.ok 22 data28_57 :=
  Block.pass (b := (Block.add (Block.part data29_59 3498 554) (Block.part data29_60 0 3817))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_59 3498 554 (by decide +kernel)) (Block.ok.part holds29_60 0 3817 (by decide +kernel)))

theorem holds28_56 : Block.ok 22 data28_56 :=
  Block.pass (b := (Block.add (Block.part data29_58 3247 806) (Block.part data29_59 0 3498))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_58 3247 806 (by decide +kernel)) (Block.ok.part holds29_59 0 3498 (by decide +kernel)))

theorem holds28_55 : Block.ok 22 data28_55 :=
  Block.pass (b := (Block.add (Block.part data29_57 3060 993) (Block.part data29_58 0 3247))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_57 3060 993 (by decide +kernel)) (Block.ok.part holds29_58 0 3247 (by decide +kernel)))

theorem holds28_54 : Block.ok 22 data28_54 :=
  Block.pass (b := (Block.add (Block.part data29_56 2862 1190) (Block.part data29_57 0 3060))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_56 2862 1190 (by decide +kernel)) (Block.ok.part holds29_57 0 3060 (by decide +kernel)))

theorem holds28_53 : Block.ok 22 data28_53 :=
  Block.pass (b := (Block.add (Block.part data29_55 2636 1417) (Block.part data29_56 0 2862))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_55 2636 1417 (by decide +kernel)) (Block.ok.part holds29_56 0 2862 (by decide +kernel)))

theorem holds28_52 : Block.ok 22 data28_52 :=
  Block.pass (b := (Block.add (Block.part data29_54 2612 1440) (Block.part data29_55 0 2636))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_54 2612 1440 (by decide +kernel)) (Block.ok.part holds29_55 0 2636 (by decide +kernel)))

theorem holds28_51 : Block.ok 22 data28_51 :=
  Block.pass (b := (Block.add (Block.part data29_53 2435 1618) (Block.part data29_54 0 2612))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_53 2435 1618 (by decide +kernel)) (Block.ok.part holds29_54 0 2612 (by decide +kernel)))

theorem holds28_50 : Block.ok 22 data28_50 :=
  Block.pass (b := (Block.add (Block.part data29_52 2336 1716) (Block.part data29_53 0 2435))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_52 2336 1716 (by decide +kernel)) (Block.ok.part holds29_53 0 2435 (by decide +kernel)))

theorem holds28_49 : Block.ok 22 data28_49 :=
  Block.pass (b := (Block.add (Block.part data29_51 2114 1939) (Block.part data29_52 0 2336))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_51 2114 1939 (by decide +kernel)) (Block.ok.part holds29_52 0 2336 (by decide +kernel)))

theorem holds28_48 : Block.ok 22 data28_48 :=
  Block.pass (b := (Block.add (Block.part data29_50 1922 2130) (Block.part data29_51 0 2114))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_50 1922 2130 (by decide +kernel)) (Block.ok.part holds29_51 0 2114 (by decide +kernel)))

theorem holds28_47 : Block.ok 22 data28_47 :=
  Block.pass (b := (Block.add (Block.part data29_49 1696 2357) (Block.part data29_50 0 1922))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_49 1696 2357 (by decide +kernel)) (Block.ok.part holds29_50 0 1922 (by decide +kernel)))
