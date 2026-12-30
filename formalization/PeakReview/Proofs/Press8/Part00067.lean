module

public import PeakReview.Proofs.Press8.Part00061

/-! Terminal root 8. The kernel checks every transition on 146,489 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds40_75 : Block.ok 8 data40_75 :=
  Block.pass (b := (Block.part data41_57 495 3414)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_57 495 3414 (by decide +kernel))

theorem holds40_74 : Block.ok 8 data40_74 :=
  Block.pass (b := (Block.add (Block.part data41_56 1055 3024) (Block.part data41_57 0 495))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_56 1055 3024 (by decide +kernel)) (Block.ok.part holds41_57 0 495 (by decide +kernel)))

theorem holds40_73 : Block.ok 8 data40_73 :=
  Block.pass (b := (Block.add (Block.part data41_55 1499 2580) (Block.part data41_56 0 1055))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_55 1499 2580 (by decide +kernel)) (Block.ok.part holds41_56 0 1055 (by decide +kernel)))

theorem holds40_72 : Block.ok 8 data40_72 :=
  Block.pass (b := (Block.add (Block.part data41_54 2023 2056) (Block.part data41_55 0 1499))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_54 2023 2056 (by decide +kernel)) (Block.ok.part holds41_55 0 1499 (by decide +kernel)))

theorem holds40_71 : Block.ok 8 data40_71 :=
  Block.pass (b := (Block.add (Block.part data41_53 2722 1357) (Block.part data41_54 0 2023))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_53 2722 1357 (by decide +kernel)) (Block.ok.part holds41_54 0 2023 (by decide +kernel)))

theorem holds40_70 : Block.ok 8 data40_70 :=
  Block.pass (b := (Block.add (Block.part data41_52 3473 606) (Block.part data41_53 0 2722))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_52 3473 606 (by decide +kernel)) (Block.ok.part holds41_53 0 2722 (by decide +kernel)))

theorem holds40_69 : Block.ok 8 data40_69 :=
  Block.pass (b := (Block.part data41_52 99 3374)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_52 99 3374 (by decide +kernel))

theorem holds40_68 : Block.ok 8 data40_68 :=
  Block.pass (b := (Block.add (Block.part data41_51 864 3215) (Block.part data41_52 0 99))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_51 864 3215 (by decide +kernel)) (Block.ok.part holds41_52 0 99 (by decide +kernel)))

theorem holds40_67 : Block.ok 8 data40_67 :=
  Block.pass (b := (Block.add (Block.part data41_50 1769 2310) (Block.part data41_51 0 864))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_50 1769 2310 (by decide +kernel)) (Block.ok.part holds41_51 0 864 (by decide +kernel)))

theorem holds40_66 : Block.ok 8 data40_66 :=
  Block.pass (b := (Block.add (Block.part data41_49 2771 1308) (Block.part data41_50 0 1769))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_49 2771 1308 (by decide +kernel)) (Block.ok.part holds41_50 0 1769 (by decide +kernel)))

theorem holds40_65 : Block.ok 8 data40_65 :=
  Block.pass (b := (Block.add (Block.part data41_48 3607 472) (Block.part data41_49 0 2771))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_48 3607 472 (by decide +kernel)) (Block.ok.part holds41_49 0 2771 (by decide +kernel)))

theorem holds40_64 : Block.ok 8 data40_64 :=
  Block.pass (b := (Block.part data41_48 236 3371)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_48 236 3371 (by decide +kernel))

theorem holds40_63 : Block.ok 8 data40_63 :=
  Block.pass (b := (Block.add (Block.part data41_47 1120 2959) (Block.part data41_48 0 236))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_47 1120 2959 (by decide +kernel)) (Block.ok.part holds41_48 0 236 (by decide +kernel)))

theorem holds40_62 : Block.ok 8 data40_62 :=
  Block.pass (b := (Block.add (Block.part data41_46 1987 2092) (Block.part data41_47 0 1120))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_46 1987 2092 (by decide +kernel)) (Block.ok.part holds41_47 0 1120 (by decide +kernel)))

theorem holds40_61 : Block.ok 8 data40_61 :=
  Block.pass (b := (Block.add (Block.part data41_45 2833 1246) (Block.part data41_46 0 1987))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_45 2833 1246 (by decide +kernel)) (Block.ok.part holds41_46 0 1987 (by decide +kernel)))

theorem holds40_60 : Block.ok 8 data40_60 :=
  Block.pass (b := (Block.add (Block.part data41_44 3737 342) (Block.part data41_45 0 2833))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_44 3737 342 (by decide +kernel)) (Block.ok.part holds41_45 0 2833 (by decide +kernel)))

theorem holds40_59 : Block.ok 8 data40_59 :=
  Block.pass (b := (Block.part data41_44 612 3125)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_44 612 3125 (by decide +kernel))

theorem holds40_58 : Block.ok 8 data40_58 :=
  Block.pass (b := (Block.add (Block.part data41_43 1586 2493) (Block.part data41_44 0 612))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_43 1586 2493 (by decide +kernel)) (Block.ok.part holds41_44 0 612 (by decide +kernel)))

theorem holds40_57 : Block.ok 8 data40_57 :=
  Block.pass (b := (Block.add (Block.part data41_42 2403 1676) (Block.part data41_43 0 1586))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_42 2403 1676 (by decide +kernel)) (Block.ok.part holds41_43 0 1586 (by decide +kernel)))

theorem holds40_56 : Block.ok 8 data40_56 :=
  Block.pass (b := (Block.add (Block.part data41_41 3197 882) (Block.part data41_42 0 2403))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_41 3197 882 (by decide +kernel)) (Block.ok.part holds41_42 0 2403 (by decide +kernel)))

theorem holds40_55 : Block.ok 8 data40_55 :=
  Block.pass (b := (Block.part data41_41 62 3135)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_41 62 3135 (by decide +kernel))

theorem holds40_54 : Block.ok 8 data40_54 :=
  Block.pass (b := (Block.add (Block.part data41_40 778 3301) (Block.part data41_41 0 62))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_40 778 3301 (by decide +kernel)) (Block.ok.part holds41_41 0 62 (by decide +kernel)))

theorem holds40_53 : Block.ok 8 data40_53 :=
  Block.pass (b := (Block.add (Block.part data41_39 1334 2745) (Block.part data41_40 0 778))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_39 1334 2745 (by decide +kernel)) (Block.ok.part holds41_40 0 778 (by decide +kernel)))

theorem holds40_52 : Block.ok 8 data40_52 :=
  Block.pass (b := (Block.add (Block.part data41_38 1846 2233) (Block.part data41_39 0 1334))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_38 1846 2233 (by decide +kernel)) (Block.ok.part holds41_39 0 1334 (by decide +kernel)))

theorem holds40_51 : Block.ok 8 data40_51 :=
  Block.pass (b := (Block.add (Block.part data41_37 2359 1720) (Block.part data41_38 0 1846))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_37 2359 1720 (by decide +kernel)) (Block.ok.part holds41_38 0 1846 (by decide +kernel)))

theorem holds40_50 : Block.ok 8 data40_50 :=
  Block.pass (b := (Block.add (Block.part data41_36 2799 1280) (Block.part data41_37 0 2359))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_36 2799 1280 (by decide +kernel)) (Block.ok.part holds41_37 0 2359 (by decide +kernel)))

theorem holds40_49 : Block.ok 8 data40_49 :=
  Block.pass (b := (Block.add (Block.part data41_35 3280 799) (Block.part data41_36 0 2799))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_35 3280 799 (by decide +kernel)) (Block.ok.part holds41_36 0 2799 (by decide +kernel)))

theorem holds40_48 : Block.ok 8 data40_48 :=
  Block.pass (b := (Block.add (Block.part data41_34 3970 109) (Block.part data41_35 0 3280))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_34 3970 109 (by decide +kernel)) (Block.ok.part holds41_35 0 3280 (by decide +kernel)))

theorem holds40_47 : Block.ok 8 data40_47 :=
  Block.pass (b := (Block.part data41_34 789 3181)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_34 789 3181 (by decide +kernel))

theorem holds40_46 : Block.ok 8 data40_46 :=
  Block.pass (b := (Block.add (Block.part data41_33 2011 2068) (Block.part data41_34 0 789))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_33 2011 2068 (by decide +kernel)) (Block.ok.part holds41_34 0 789 (by decide +kernel)))

theorem holds40_45 : Block.ok 8 data40_45 :=
  Block.pass (b := (Block.add (Block.part data41_32 3280 799) (Block.part data41_33 0 2011))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_32 3280 799 (by decide +kernel)) (Block.ok.part holds41_33 0 2011 (by decide +kernel)))

theorem holds40_44 : Block.ok 8 data40_44 :=
  Block.pass (b := (Block.part data41_32 356 2924)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_32 356 2924 (by decide +kernel))

theorem holds40_43 : Block.ok 8 data40_43 :=
  Block.pass (b := (Block.add (Block.part data41_31 1633 2447) (Block.part data41_32 0 356))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_31 1633 2447 (by decide +kernel)) (Block.ok.part holds41_32 0 356 (by decide +kernel)))

theorem holds40_42 : Block.ok 8 data40_42 :=
  Block.pass (b := (Block.add (Block.part data41_30 2863 1216) (Block.part data41_31 0 1633))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_30 2863 1216 (by decide +kernel)) (Block.ok.part holds41_31 0 1633 (by decide +kernel)))

theorem holds40_41 : Block.ok 8 data40_41 :=
  Block.pass (b := (Block.part data41_30 59 2804)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_30 59 2804 (by decide +kernel))

theorem holds40_40 : Block.ok 8 data40_40 :=
  Block.pass (b := (Block.add (Block.part data41_29 1330 2749) (Block.part data41_30 0 59))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_29 1330 2749 (by decide +kernel)) (Block.ok.part holds41_30 0 59 (by decide +kernel)))
