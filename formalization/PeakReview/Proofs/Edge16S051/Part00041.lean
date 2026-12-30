module

public import PeakReview.Proofs.Edge16S051.Part00034

/-! Terminal root 16. The kernel checks every transition on 168,055 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 3799 181) (Block.part data22_7 0 3622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 3799 181 (by decide +kernel)) (Block.ok.part holds22_7 0 3622 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 3754 226) (Block.part data22_6 0 3799))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 3754 226 (by decide +kernel)) (Block.ok.part holds22_6 0 3799 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 3779 200) (Block.part data22_5 0 3754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3779 200 (by decide +kernel)) (Block.ok.part holds22_5 0 3754 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 3839 141) (Block.part data22_4 0 3779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3839 141 (by decide +kernel)) (Block.ok.part holds22_4 0 3779 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 3920 60) (Block.part data22_3 0 3839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3920 60 (by decide +kernel)) (Block.ok.part holds22_3 0 3839 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_2 117 3803)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 117 3803 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_1 85 3895) (Block.part data22_2 0 117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 85 3895 (by decide +kernel)) (Block.ok.part holds22_2 0 117 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.add data22_0 (Block.part data22_1 0 85))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds22_0 (Block.ok.part holds22_1 0 85 (by decide +kernel)))

theorem holds20_60 : Block.ok 16 data20_60 :=
  Block.pass (b := (Block.part data21_56 948 3019)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_56 948 3019 (by decide +kernel))

theorem holds20_59 : Block.ok 16 data20_59 :=
  Block.pass (b := (Block.add (Block.part data21_55 1561 2406) (Block.part data21_56 0 948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_55 1561 2406 (by decide +kernel)) (Block.ok.part holds21_56 0 948 (by decide +kernel)))

theorem holds20_58 : Block.ok 16 data20_58 :=
  Block.pass (b := (Block.add (Block.part data21_54 2026 1941) (Block.part data21_55 0 1561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_54 2026 1941 (by decide +kernel)) (Block.ok.part holds21_55 0 1561 (by decide +kernel)))

theorem holds20_57 : Block.ok 16 data20_57 :=
  Block.pass (b := (Block.add (Block.part data21_53 2583 1384) (Block.part data21_54 0 2026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_53 2583 1384 (by decide +kernel)) (Block.ok.part holds21_54 0 2026 (by decide +kernel)))

theorem holds20_56 : Block.ok 16 data20_56 :=
  Block.pass (b := (Block.add (Block.part data21_52 3062 905) (Block.part data21_53 0 2583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_52 3062 905 (by decide +kernel)) (Block.ok.part holds21_53 0 2583 (by decide +kernel)))

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.add (Block.part data21_51 3525 442) (Block.part data21_52 0 3062))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_51 3525 442 (by decide +kernel)) (Block.ok.part holds21_52 0 3062 (by decide +kernel)))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part data21_50 3750 217) (Block.part data21_51 0 3525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_50 3750 217 (by decide +kernel)) (Block.ok.part holds21_51 0 3525 (by decide +kernel)))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part data21_49 3907 60) (Block.part data21_50 0 3750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_49 3907 60 (by decide +kernel)) (Block.ok.part holds21_50 0 3750 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.part data21_49 174 3733)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_49 174 3733 (by decide +kernel))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_48 300 3667) (Block.part data21_49 0 174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_48 300 3667 (by decide +kernel)) (Block.ok.part holds21_49 0 174 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_47 485 3482) (Block.part data21_48 0 300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 485 3482 (by decide +kernel)) (Block.ok.part holds21_48 0 300 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_46 700 3267) (Block.part data21_47 0 485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 700 3267 (by decide +kernel)) (Block.ok.part holds21_47 0 485 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part data21_45 879 3088) (Block.part data21_46 0 700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 879 3088 (by decide +kernel)) (Block.ok.part holds21_46 0 700 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_44 1063 2904) (Block.part data21_45 0 879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 1063 2904 (by decide +kernel)) (Block.ok.part holds21_45 0 879 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_43 1334 2633) (Block.part data21_44 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 1334 2633 (by decide +kernel)) (Block.ok.part holds21_44 0 1063 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_42 1630 2336) (Block.part data21_43 0 1334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 1630 2336 (by decide +kernel)) (Block.ok.part holds21_43 0 1334 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_41 2058 1909) (Block.part data21_42 0 1630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 2058 1909 (by decide +kernel)) (Block.ok.part holds21_42 0 1630 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_40 2545 1422) (Block.part data21_41 0 2058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 2545 1422 (by decide +kernel)) (Block.ok.part holds21_41 0 2058 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_39 3065 902) (Block.part data21_40 0 2545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 3065 902 (by decide +kernel)) (Block.ok.part holds21_40 0 2545 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_38 3529 438) (Block.part data21_39 0 3065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 3529 438 (by decide +kernel)) (Block.ok.part holds21_39 0 3065 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.part data21_38 15 3514)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_38 15 3514 (by decide +kernel))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_37 464 3503) (Block.part data21_38 0 15))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 464 3503 (by decide +kernel)) (Block.ok.part holds21_38 0 15 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_36 847 3120) (Block.part data21_37 0 464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 847 3120 (by decide +kernel)) (Block.ok.part holds21_37 0 464 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_35 1184 2783) (Block.part data21_36 0 847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 1184 2783 (by decide +kernel)) (Block.ok.part holds21_36 0 847 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_34 1478 2489) (Block.part data21_35 0 1184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 1478 2489 (by decide +kernel)) (Block.ok.part holds21_35 0 1184 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_33 1648 2319) (Block.part data21_34 0 1478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 1648 2319 (by decide +kernel)) (Block.ok.part holds21_34 0 1478 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_32 1763 2204) (Block.part data21_33 0 1648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 1763 2204 (by decide +kernel)) (Block.ok.part holds21_33 0 1648 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_31 1972 1995) (Block.part data21_32 0 1763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 1972 1995 (by decide +kernel)) (Block.ok.part holds21_32 0 1763 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_30 2105 1862) (Block.part data21_31 0 1972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 2105 1862 (by decide +kernel)) (Block.ok.part holds21_31 0 1972 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_29 2206 1761) (Block.part data21_30 0 2105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 2206 1761 (by decide +kernel)) (Block.ok.part holds21_30 0 2105 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_28 2238 1728) (Block.part data21_29 0 2206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 2238 1728 (by decide +kernel)) (Block.ok.part holds21_29 0 2206 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_27 2185 1782) (Block.part data21_28 0 2238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 2185 1782 (by decide +kernel)) (Block.ok.part holds21_28 0 2238 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_26 2470 1497) (Block.part data21_27 0 2185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 2470 1497 (by decide +kernel)) (Block.ok.part holds21_27 0 2185 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_25 2653 1314) (Block.part data21_26 0 2470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 2653 1314 (by decide +kernel)) (Block.ok.part holds21_26 0 2470 (by decide +kernel)))
