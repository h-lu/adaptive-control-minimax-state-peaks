module

public import PeakReview.Proofs.Press8.Part00025

/-! Terminal root 8. The kernel checks every transition on 147,158 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds43_2 : Block.ok 8 data43_2 :=
  Block.pass (b := (Block.part data44_1 624 2165)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_1 624 2165 (by decide +kernel))

theorem holds43_1 : Block.ok 8 data43_1 :=
  Block.pass (b := (Block.add (Block.part data44_0 2515 1569) (Block.part data44_1 0 624))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_0 2515 1569 (by decide +kernel)) (Block.ok.part holds44_1 0 624 (by decide +kernel)))

theorem holds43_0 : Block.ok 8 data43_0 :=
  Block.pass (b := (Block.part data44_0 0 2515)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_0 0 2515 (by decide +kernel))

theorem holds42_70 : Block.ok 8 data42_70 :=
  Block.pass (b := (Block.part data43_53 1659 2369)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_53 1659 2369 (by decide +kernel))

theorem holds42_69 : Block.ok 8 data42_69 :=
  Block.pass (b := (Block.add (Block.part data43_52 2682 1345) (Block.part data43_53 0 1659))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_52 2682 1345 (by decide +kernel)) (Block.ok.part holds43_53 0 1659 (by decide +kernel)))

theorem holds42_68 : Block.ok 8 data42_68 :=
  Block.pass (b := (Block.add (Block.part data43_51 3390 638) (Block.part data43_52 0 2682))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_51 3390 638 (by decide +kernel)) (Block.ok.part holds43_52 0 2682 (by decide +kernel)))

theorem holds42_67 : Block.ok 8 data42_67 :=
  Block.pass (b := (Block.part data43_51 44 3346)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_51 44 3346 (by decide +kernel))

theorem holds42_66 : Block.ok 8 data42_66 :=
  Block.pass (b := (Block.add (Block.part data43_50 469 3558) (Block.part data43_51 0 44))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_50 469 3558 (by decide +kernel)) (Block.ok.part holds43_51 0 44 (by decide +kernel)))

theorem holds42_65 : Block.ok 8 data42_65 :=
  Block.pass (b := (Block.add (Block.part data43_49 1226 2802) (Block.part data43_50 0 469))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_49 1226 2802 (by decide +kernel)) (Block.ok.part holds43_50 0 469 (by decide +kernel)))

theorem holds42_64 : Block.ok 8 data42_64 :=
  Block.pass (b := (Block.add (Block.part data43_48 1541 2486) (Block.part data43_49 0 1226))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_48 1541 2486 (by decide +kernel)) (Block.ok.part holds43_49 0 1226 (by decide +kernel)))

theorem holds42_63 : Block.ok 8 data42_63 :=
  Block.pass (b := (Block.add (Block.part data43_47 2120 1908) (Block.part data43_48 0 1541))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_47 2120 1908 (by decide +kernel)) (Block.ok.part holds43_48 0 1541 (by decide +kernel)))

theorem holds42_62 : Block.ok 8 data42_62 :=
  Block.pass (b := (Block.add (Block.part data43_46 3013 1014) (Block.part data43_47 0 2120))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_46 3013 1014 (by decide +kernel)) (Block.ok.part holds43_47 0 2120 (by decide +kernel)))

theorem holds42_61 : Block.ok 8 data42_61 :=
  Block.pass (b := (Block.add (Block.part data43_45 3608 420) (Block.part data43_46 0 3013))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_45 3608 420 (by decide +kernel)) (Block.ok.part holds43_46 0 3013 (by decide +kernel)))

theorem holds42_60 : Block.ok 8 data42_60 :=
  Block.pass (b := (Block.part data43_45 489 3119)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_45 489 3119 (by decide +kernel))

theorem holds42_59 : Block.ok 8 data42_59 :=
  Block.pass (b := (Block.add (Block.part data43_44 1039 2988) (Block.part data43_45 0 489))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_44 1039 2988 (by decide +kernel)) (Block.ok.part holds43_45 0 489 (by decide +kernel)))

theorem holds42_58 : Block.ok 8 data42_58 :=
  Block.pass (b := (Block.add (Block.part data43_43 1616 2412) (Block.part data43_44 0 1039))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_43 1616 2412 (by decide +kernel)) (Block.ok.part holds43_44 0 1039 (by decide +kernel)))

theorem holds42_57 : Block.ok 8 data42_57 :=
  Block.pass (b := (Block.add (Block.part data43_42 2110 1917) (Block.part data43_43 0 1616))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_42 2110 1917 (by decide +kernel)) (Block.ok.part holds43_43 0 1616 (by decide +kernel)))

theorem holds42_56 : Block.ok 8 data42_56 :=
  Block.pass (b := (Block.add (Block.part data43_41 2634 1394) (Block.part data43_42 0 2110))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_41 2634 1394 (by decide +kernel)) (Block.ok.part holds43_42 0 2110 (by decide +kernel)))

theorem holds42_55 : Block.ok 8 data42_55 :=
  Block.pass (b := (Block.add (Block.part data43_40 3259 768) (Block.part data43_41 0 2634))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_40 3259 768 (by decide +kernel)) (Block.ok.part holds43_41 0 2634 (by decide +kernel)))

theorem holds42_54 : Block.ok 8 data42_54 :=
  Block.pass (b := (Block.add (Block.part data43_39 3866 161) (Block.part data43_40 0 3259))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_39 3866 161 (by decide +kernel)) (Block.ok.part holds43_40 0 3259 (by decide +kernel)))

theorem holds42_53 : Block.ok 8 data42_53 :=
  Block.pass (b := (Block.part data43_39 527 3339)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_39 527 3339 (by decide +kernel))

theorem holds42_52 : Block.ok 8 data42_52 :=
  Block.pass (b := (Block.add (Block.part data43_38 1067 2961) (Block.part data43_39 0 527))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_38 1067 2961 (by decide +kernel)) (Block.ok.part holds43_39 0 527 (by decide +kernel)))

theorem holds42_51 : Block.ok 8 data42_51 :=
  Block.pass (b := (Block.add (Block.part data43_37 1444 2583) (Block.part data43_38 0 1067))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_37 1444 2583 (by decide +kernel)) (Block.ok.part holds43_38 0 1067 (by decide +kernel)))

theorem holds42_50 : Block.ok 8 data42_50 :=
  Block.pass (b := (Block.add (Block.part data43_36 1789 2239) (Block.part data43_37 0 1444))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_36 1789 2239 (by decide +kernel)) (Block.ok.part holds43_37 0 1444 (by decide +kernel)))

theorem holds42_49 : Block.ok 8 data42_49 :=
  Block.pass (b := (Block.add (Block.part data43_35 2268 1759) (Block.part data43_36 0 1789))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_35 2268 1759 (by decide +kernel)) (Block.ok.part holds43_36 0 1789 (by decide +kernel)))

theorem holds42_48 : Block.ok 8 data42_48 :=
  Block.pass (b := (Block.add (Block.part data43_34 2978 1050) (Block.part data43_35 0 2268))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_34 2978 1050 (by decide +kernel)) (Block.ok.part holds43_35 0 2268 (by decide +kernel)))

theorem holds42_47 : Block.ok 8 data42_47 :=
  Block.pass (b := (Block.add (Block.part data43_33 3470 557) (Block.part data43_34 0 2978))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_33 3470 557 (by decide +kernel)) (Block.ok.part holds43_34 0 2978 (by decide +kernel)))

theorem holds42_46 : Block.ok 8 data42_46 :=
  Block.pass (b := (Block.part data43_33 32 3438)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_33 32 3438 (by decide +kernel))

theorem holds42_45 : Block.ok 8 data42_45 :=
  Block.pass (b := (Block.add (Block.part data43_32 1131 2897) (Block.part data43_33 0 32))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_32 1131 2897 (by decide +kernel)) (Block.ok.part holds43_33 0 32 (by decide +kernel)))

theorem holds42_44 : Block.ok 8 data42_44 :=
  Block.pass (b := (Block.add (Block.part data43_31 2373 1654) (Block.part data43_32 0 1131))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_31 2373 1654 (by decide +kernel)) (Block.ok.part holds43_32 0 1131 (by decide +kernel)))

theorem holds42_43 : Block.ok 8 data42_43 :=
  Block.pass (b := (Block.add (Block.part data43_30 3655 373) (Block.part data43_31 0 2373))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_30 3655 373 (by decide +kernel)) (Block.ok.part holds43_31 0 2373 (by decide +kernel)))

theorem holds42_42 : Block.ok 8 data42_42 :=
  Block.pass (b := (Block.part data43_30 904 2751)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_30 904 2751 (by decide +kernel))

theorem holds42_41 : Block.ok 8 data42_41 :=
  Block.pass (b := (Block.add (Block.part data43_29 1938 2089) (Block.part data43_30 0 904))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_29 1938 2089 (by decide +kernel)) (Block.ok.part holds43_30 0 904 (by decide +kernel)))

theorem holds42_40 : Block.ok 8 data42_40 :=
  Block.pass (b := (Block.add (Block.part data43_28 2836 1192) (Block.part data43_29 0 1938))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_28 2836 1192 (by decide +kernel)) (Block.ok.part holds43_29 0 1938 (by decide +kernel)))

theorem holds42_39 : Block.ok 8 data42_39 :=
  Block.pass (b := (Block.add (Block.part data43_27 3774 253) (Block.part data43_28 0 2836))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_27 3774 253 (by decide +kernel)) (Block.ok.part holds43_28 0 2836 (by decide +kernel)))

theorem holds42_38 : Block.ok 8 data42_38 :=
  Block.pass (b := (Block.part data43_27 612 3162)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_27 612 3162 (by decide +kernel))
