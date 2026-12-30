module

public import PeakReview.Proofs.Press8.Part00163

/-! Terminal root 8. The kernel checks every transition on 146,456 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds36_54 : Block.ok 8 data36_54 :=
  Block.pass (b := (Block.add (Block.part data37_60 354 3740) (Block.part data37_61 0 787))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_60 354 3740 (by decide +kernel)) (Block.ok.part holds37_61 0 787 (by decide +kernel)))

theorem holds36_53 : Block.ok 8 data36_53 :=
  Block.pass (b := (Block.add (Block.part data37_58 4014 80) (Block.add data37_59 (Block.part data37_60 0 354)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_58 4014 80 (by decide +kernel)) (Block.ok.add holds37_59 (Block.ok.part holds37_60 0 354 (by decide +kernel))))

theorem holds36_52 : Block.ok 8 data36_52 :=
  Block.pass (b := (Block.add (Block.part data37_57 3650 444) (Block.part data37_58 0 4014))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_57 3650 444 (by decide +kernel)) (Block.ok.part holds37_58 0 4014 (by decide +kernel)))

theorem holds36_51 : Block.ok 8 data36_51 :=
  Block.pass (b := (Block.add (Block.part data37_56 3196 897) (Block.part data37_57 0 3650))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_56 3196 897 (by decide +kernel)) (Block.ok.part holds37_57 0 3650 (by decide +kernel)))

theorem holds36_50 : Block.ok 8 data36_50 :=
  Block.pass (b := (Block.add (Block.part data37_55 2713 1381) (Block.part data37_56 0 3196))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_55 2713 1381 (by decide +kernel)) (Block.ok.part holds37_56 0 3196 (by decide +kernel)))

theorem holds36_49 : Block.ok 8 data36_49 :=
  Block.pass (b := (Block.add (Block.part data37_54 2302 1792) (Block.part data37_55 0 2713))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_54 2302 1792 (by decide +kernel)) (Block.ok.part holds37_55 0 2713 (by decide +kernel)))

theorem holds36_48 : Block.ok 8 data36_48 :=
  Block.pass (b := (Block.add (Block.part data37_53 1819 2275) (Block.part data37_54 0 2302))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_53 1819 2275 (by decide +kernel)) (Block.ok.part holds37_54 0 2302 (by decide +kernel)))

theorem holds36_47 : Block.ok 8 data36_47 :=
  Block.pass (b := (Block.add (Block.part data37_52 1152 2942) (Block.part data37_53 0 1819))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_52 1152 2942 (by decide +kernel)) (Block.ok.part holds37_53 0 1819 (by decide +kernel)))

theorem holds36_46 : Block.ok 8 data36_46 :=
  Block.pass (b := (Block.add (Block.part data37_51 446 3648) (Block.part data37_52 0 1152))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_51 446 3648 (by decide +kernel)) (Block.ok.part holds37_52 0 1152 (by decide +kernel)))

theorem holds36_45 : Block.ok 8 data36_45 :=
  Block.pass (b := (Block.add (Block.part data37_49 3962 131) (Block.add data37_50 (Block.part data37_51 0 446)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_49 3962 131 (by decide +kernel)) (Block.ok.add holds37_50 (Block.ok.part holds37_51 0 446 (by decide +kernel))))

theorem holds36_44 : Block.ok 8 data36_44 :=
  Block.pass (b := (Block.add (Block.part data37_48 3351 743) (Block.part data37_49 0 3962))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_48 3351 743 (by decide +kernel)) (Block.ok.part holds37_49 0 3962 (by decide +kernel)))

theorem holds36_43 : Block.ok 8 data36_43 :=
  Block.pass (b := (Block.add (Block.part data37_47 2655 1439) (Block.part data37_48 0 3351))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_47 2655 1439 (by decide +kernel)) (Block.ok.part holds37_48 0 3351 (by decide +kernel)))

theorem holds36_42 : Block.ok 8 data36_42 :=
  Block.pass (b := (Block.add (Block.part data37_46 2166 1928) (Block.part data37_47 0 2655))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_46 2166 1928 (by decide +kernel)) (Block.ok.part holds37_47 0 2655 (by decide +kernel)))

theorem holds36_41 : Block.ok 8 data36_41 :=
  Block.pass (b := (Block.add (Block.part data37_45 1604 2490) (Block.part data37_46 0 2166))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_45 1604 2490 (by decide +kernel)) (Block.ok.part holds37_46 0 2166 (by decide +kernel)))

theorem holds36_40 : Block.ok 8 data36_40 :=
  Block.pass (b := (Block.add (Block.part data37_44 1041 3053) (Block.part data37_45 0 1604))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_44 1041 3053 (by decide +kernel)) (Block.ok.part holds37_45 0 1604 (by decide +kernel)))

theorem holds36_39 : Block.ok 8 data36_39 :=
  Block.pass (b := (Block.add (Block.part data37_43 480 3614) (Block.part data37_44 0 1041))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_43 480 3614 (by decide +kernel)) (Block.ok.part holds37_44 0 1041 (by decide +kernel)))

theorem holds36_38 : Block.ok 8 data36_38 :=
  Block.pass (b := (Block.add (Block.part data37_41 4011 83) (Block.add data37_42 (Block.part data37_43 0 480)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_41 4011 83 (by decide +kernel)) (Block.ok.add holds37_42 (Block.ok.part holds37_43 0 480 (by decide +kernel))))

theorem holds36_37 : Block.ok 8 data36_37 :=
  Block.pass (b := (Block.add (Block.part data37_40 3432 662) (Block.part data37_41 0 4011))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_40 3432 662 (by decide +kernel)) (Block.ok.part holds37_41 0 4011 (by decide +kernel)))

theorem holds36_36 : Block.ok 8 data36_36 :=
  Block.pass (b := (Block.add (Block.part data37_39 2856 1238) (Block.part data37_40 0 3432))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_39 2856 1238 (by decide +kernel)) (Block.ok.part holds37_40 0 3432 (by decide +kernel)))

theorem holds36_35 : Block.ok 8 data36_35 :=
  Block.pass (b := (Block.add (Block.part data37_38 2270 1824) (Block.part data37_39 0 2856))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_38 2270 1824 (by decide +kernel)) (Block.ok.part holds37_39 0 2856 (by decide +kernel)))

theorem holds36_34 : Block.ok 8 data36_34 :=
  Block.pass (b := (Block.add (Block.part data37_37 1828 2266) (Block.part data37_38 0 2270))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_37 1828 2266 (by decide +kernel)) (Block.ok.part holds37_38 0 2270 (by decide +kernel)))

theorem holds36_33 : Block.ok 8 data36_33 :=
  Block.pass (b := (Block.add (Block.part data37_36 1436 2658) (Block.part data37_37 0 1828))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_36 1436 2658 (by decide +kernel)) (Block.ok.part holds37_37 0 1828 (by decide +kernel)))

theorem holds36_32 : Block.ok 8 data36_32 :=
  Block.pass (b := (Block.add (Block.part data37_35 1018 3075) (Block.part data37_36 0 1436))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_35 1018 3075 (by decide +kernel)) (Block.ok.part holds37_36 0 1436 (by decide +kernel)))

theorem holds36_31 : Block.ok 8 data36_31 :=
  Block.pass (b := (Block.add (Block.part data37_34 569 3525) (Block.part data37_35 0 1018))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_34 569 3525 (by decide +kernel)) (Block.ok.part holds37_35 0 1018 (by decide +kernel)))

theorem holds36_30 : Block.ok 8 data36_30 :=
  Block.pass (b := (Block.add (Block.part data37_33 140 3954) (Block.part data37_34 0 569))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_33 140 3954 (by decide +kernel)) (Block.ok.part holds37_34 0 569 (by decide +kernel)))

theorem holds36_29 : Block.ok 8 data36_29 :=
  Block.pass (b := (Block.add (Block.part data37_31 3726 368) (Block.add data37_32 (Block.part data37_33 0 140)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_31 3726 368 (by decide +kernel)) (Block.ok.add holds37_32 (Block.ok.part holds37_33 0 140 (by decide +kernel))))

theorem holds36_28 : Block.ok 8 data36_28 :=
  Block.pass (b := (Block.add (Block.part data37_30 3307 787) (Block.part data37_31 0 3726))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_30 3307 787 (by decide +kernel)) (Block.ok.part holds37_31 0 3726 (by decide +kernel)))

theorem holds36_27 : Block.ok 8 data36_27 :=
  Block.pass (b := (Block.add (Block.part data37_29 2829 1265) (Block.part data37_30 0 3307))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_29 2829 1265 (by decide +kernel)) (Block.ok.part holds37_30 0 3307 (by decide +kernel)))

theorem holds36_26 : Block.ok 8 data36_26 :=
  Block.pass (b := (Block.add (Block.part data37_28 2356 1737) (Block.part data37_29 0 2829))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_28 2356 1737 (by decide +kernel)) (Block.ok.part holds37_29 0 2829 (by decide +kernel)))

theorem holds36_25 : Block.ok 8 data36_25 :=
  Block.pass (b := (Block.add (Block.part data37_27 1742 2352) (Block.part data37_28 0 2356))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_27 1742 2352 (by decide +kernel)) (Block.ok.part holds37_28 0 2356 (by decide +kernel)))

theorem holds36_24 : Block.ok 8 data36_24 :=
  Block.pass (b := (Block.add (Block.part data37_26 1056 3038) (Block.part data37_27 0 1742))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_26 1056 3038 (by decide +kernel)) (Block.ok.part holds37_27 0 1742 (by decide +kernel)))

theorem holds36_23 : Block.ok 8 data36_23 :=
  Block.pass (b := (Block.add (Block.part data37_25 574 3520) (Block.part data37_26 0 1056))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_25 574 3520 (by decide +kernel)) (Block.ok.part holds37_26 0 1056 (by decide +kernel)))

theorem holds36_22 : Block.ok 8 data36_22 :=
  Block.pass (b := (Block.add (Block.part data37_24 21 4073) (Block.part data37_25 0 574))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_24 21 4073 (by decide +kernel)) (Block.ok.part holds37_25 0 574 (by decide +kernel)))

theorem holds36_21 : Block.ok 8 data36_21 :=
  Block.pass (b := (Block.add (Block.part data37_22 3584 510) (Block.add data37_23 (Block.part data37_24 0 21)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_22 3584 510 (by decide +kernel)) (Block.ok.add holds37_23 (Block.ok.part holds37_24 0 21 (by decide +kernel))))

theorem holds36_20 : Block.ok 8 data36_20 :=
  Block.pass (b := (Block.add (Block.part data37_21 3049 1044) (Block.part data37_22 0 3584))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_21 3049 1044 (by decide +kernel)) (Block.ok.part holds37_22 0 3584 (by decide +kernel)))

theorem holds36_19 : Block.ok 8 data36_19 :=
  Block.pass (b := (Block.add (Block.part data37_20 2467 1627) (Block.part data37_21 0 3049))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_20 2467 1627 (by decide +kernel)) (Block.ok.part holds37_21 0 3049 (by decide +kernel)))
