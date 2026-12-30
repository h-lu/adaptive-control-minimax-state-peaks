module

public import PeakReview.Proofs.Edge16S096.Part00027

/-! Terminal root 16. The kernel checks every transition on 167,816 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 2778 1224) (Block.part data22_4 0 1928))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2778 1224 (by decide +kernel)) (Block.ok.part holds22_4 0 1928 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 3702 299) (Block.part data22_3 0 2778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3702 299 (by decide +kernel)) (Block.ok.part holds22_3 0 2778 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.part data22_2 671 3031)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 671 3031 (by decide +kernel))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 1523 2479) (Block.part data22_2 0 671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 1523 2479 (by decide +kernel)) (Block.ok.part holds22_2 0 671 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2520 1481) (Block.part data22_1 0 1523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2520 1481 (by decide +kernel)) (Block.ok.part holds22_1 0 1523 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2520)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2520 (by decide +kernel))

theorem holds20_60 : Block.ok 16 data20_60 :=
  Block.pass (b := (Block.part data21_58 109 3914)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_58 109 3914 (by decide +kernel))

theorem holds20_59 : Block.ok 16 data20_59 :=
  Block.pass (b := (Block.add (Block.part data21_56 3988 35) (Block.add data21_57 (Block.part data21_58 0 109)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_56 3988 35 (by decide +kernel)) (Block.ok.add holds21_57 (Block.ok.part holds21_58 0 109 (by decide +kernel))))

theorem holds20_58 : Block.ok 16 data20_58 :=
  Block.pass (b := (Block.add (Block.part data21_55 3715 308) (Block.part data21_56 0 3988))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_55 3715 308 (by decide +kernel)) (Block.ok.part holds21_56 0 3988 (by decide +kernel)))

theorem holds20_57 : Block.ok 16 data20_57 :=
  Block.pass (b := (Block.add (Block.part data21_54 3401 622) (Block.part data21_55 0 3715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_54 3401 622 (by decide +kernel)) (Block.ok.part holds21_55 0 3715 (by decide +kernel)))

theorem holds20_56 : Block.ok 16 data20_56 :=
  Block.pass (b := (Block.add (Block.part data21_53 3001 1022) (Block.part data21_54 0 3401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_53 3001 1022 (by decide +kernel)) (Block.ok.part holds21_54 0 3401 (by decide +kernel)))

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.add (Block.part data21_52 2649 1374) (Block.part data21_53 0 3001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_52 2649 1374 (by decide +kernel)) (Block.ok.part holds21_53 0 3001 (by decide +kernel)))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part data21_51 2458 1564) (Block.part data21_52 0 2649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_51 2458 1564 (by decide +kernel)) (Block.ok.part holds21_52 0 2649 (by decide +kernel)))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part data21_50 2446 1577) (Block.part data21_51 0 2458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_50 2446 1577 (by decide +kernel)) (Block.ok.part holds21_51 0 2458 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.add (Block.part data21_49 2328 1695) (Block.part data21_50 0 2446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_49 2328 1695 (by decide +kernel)) (Block.ok.part holds21_50 0 2446 (by decide +kernel)))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_48 2025 1998) (Block.part data21_49 0 2328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_48 2025 1998 (by decide +kernel)) (Block.ok.part holds21_49 0 2328 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_47 1618 2405) (Block.part data21_48 0 2025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 1618 2405 (by decide +kernel)) (Block.ok.part holds21_48 0 2025 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_46 1327 2696) (Block.part data21_47 0 1618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 1327 2696 (by decide +kernel)) (Block.ok.part holds21_47 0 1618 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part data21_45 1041 2982) (Block.part data21_46 0 1327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 1041 2982 (by decide +kernel)) (Block.ok.part holds21_46 0 1327 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_44 901 3121) (Block.part data21_45 0 1041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 901 3121 (by decide +kernel)) (Block.ok.part holds21_45 0 1041 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_43 788 3235) (Block.part data21_44 0 901))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 788 3235 (by decide +kernel)) (Block.ok.part holds21_44 0 901 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_42 701 3322) (Block.part data21_43 0 788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 701 3322 (by decide +kernel)) (Block.ok.part holds21_43 0 788 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_41 515 3508) (Block.part data21_42 0 701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 515 3508 (by decide +kernel)) (Block.ok.part holds21_42 0 701 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_40 462 3561) (Block.part data21_41 0 515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 462 3561 (by decide +kernel)) (Block.ok.part holds21_41 0 515 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_39 620 3403) (Block.part data21_40 0 462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 620 3403 (by decide +kernel)) (Block.ok.part holds21_40 0 462 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_38 627 3396) (Block.part data21_39 0 620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 627 3396 (by decide +kernel)) (Block.ok.part holds21_39 0 620 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_37 553 3470) (Block.part data21_38 0 627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 553 3470 (by decide +kernel)) (Block.ok.part holds21_38 0 627 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_36 528 3494) (Block.part data21_37 0 553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 528 3494 (by decide +kernel)) (Block.ok.part holds21_37 0 553 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_35 549 3474) (Block.part data21_36 0 528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 549 3474 (by decide +kernel)) (Block.ok.part holds21_36 0 528 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_34 546 3477) (Block.part data21_35 0 549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 546 3477 (by decide +kernel)) (Block.ok.part holds21_35 0 549 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_33 634 3389) (Block.part data21_34 0 546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 634 3389 (by decide +kernel)) (Block.ok.part holds21_34 0 546 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_32 682 3341) (Block.part data21_33 0 634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 682 3341 (by decide +kernel)) (Block.ok.part holds21_33 0 634 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_31 797 3226) (Block.part data21_32 0 682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 797 3226 (by decide +kernel)) (Block.ok.part holds21_32 0 682 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_30 863 3160) (Block.part data21_31 0 797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 863 3160 (by decide +kernel)) (Block.ok.part holds21_31 0 797 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_29 901 3121) (Block.part data21_30 0 863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 901 3121 (by decide +kernel)) (Block.ok.part holds21_30 0 863 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_28 934 3089) (Block.part data21_29 0 901))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 934 3089 (by decide +kernel)) (Block.ok.part holds21_29 0 901 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_27 1030 2993) (Block.part data21_28 0 934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 1030 2993 (by decide +kernel)) (Block.ok.part holds21_28 0 934 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_26 1244 2779) (Block.part data21_27 0 1030))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 1244 2779 (by decide +kernel)) (Block.ok.part holds21_27 0 1030 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_25 1453 2570) (Block.part data21_26 0 1244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 1453 2570 (by decide +kernel)) (Block.ok.part holds21_26 0 1244 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_24 1585 2438) (Block.part data21_25 0 1453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 1585 2438 (by decide +kernel)) (Block.ok.part holds21_25 0 1453 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_23 1662 2361) (Block.part data21_24 0 1585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 1662 2361 (by decide +kernel)) (Block.ok.part holds21_24 0 1585 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_22 1641 2381) (Block.part data21_23 0 1662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 1641 2381 (by decide +kernel)) (Block.ok.part holds21_23 0 1662 (by decide +kernel)))
