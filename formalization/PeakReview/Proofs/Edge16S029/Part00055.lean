module

public import PeakReview.Proofs.Edge16S029.Part00048

/-! Terminal root 16. The kernel checks every transition on 168,862 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3790)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3790 (by decide +kernel))

theorem holds19_61 : Block.ok 16 data19_61 :=
  Block.pass (b := (Block.add (Block.part data20_66 3960 17) data20_67)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_66 3960 17 (by decide +kernel)) holds20_67)

theorem holds19_60 : Block.ok 16 data19_60 :=
  Block.pass (b := (Block.add (Block.part data20_65 3893 84) (Block.part data20_66 0 3960))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_65 3893 84 (by decide +kernel)) (Block.ok.part holds20_66 0 3960 (by decide +kernel)))

theorem holds19_59 : Block.ok 16 data19_59 :=
  Block.pass (b := (Block.add (Block.part data20_64 3744 233) (Block.part data20_65 0 3893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_64 3744 233 (by decide +kernel)) (Block.ok.part holds20_65 0 3893 (by decide +kernel)))

theorem holds19_58 : Block.ok 16 data19_58 :=
  Block.pass (b := (Block.add (Block.part data20_63 3514 464) (Block.part data20_64 0 3744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_63 3514 464 (by decide +kernel)) (Block.ok.part holds20_64 0 3744 (by decide +kernel)))

theorem holds19_57 : Block.ok 16 data19_57 :=
  Block.pass (b := (Block.add (Block.part data20_62 3199 778) (Block.part data20_63 0 3514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_62 3199 778 (by decide +kernel)) (Block.ok.part holds20_63 0 3514 (by decide +kernel)))

theorem holds19_56 : Block.ok 16 data19_56 :=
  Block.pass (b := (Block.add (Block.part data20_61 2787 1190) (Block.part data20_62 0 3199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_61 2787 1190 (by decide +kernel)) (Block.ok.part holds20_62 0 3199 (by decide +kernel)))

theorem holds19_55 : Block.ok 16 data19_55 :=
  Block.pass (b := (Block.add (Block.part data20_60 2261 1716) (Block.part data20_61 0 2787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_60 2261 1716 (by decide +kernel)) (Block.ok.part holds20_61 0 2787 (by decide +kernel)))

theorem holds19_54 : Block.ok 16 data19_54 :=
  Block.pass (b := (Block.add (Block.part data20_59 1779 2199) (Block.part data20_60 0 2261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_59 1779 2199 (by decide +kernel)) (Block.ok.part holds20_60 0 2261 (by decide +kernel)))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part data20_58 1304 2673) (Block.part data20_59 0 1779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_58 1304 2673 (by decide +kernel)) (Block.ok.part holds20_59 0 1779 (by decide +kernel)))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_57 828 3149) (Block.part data20_58 0 1304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_57 828 3149 (by decide +kernel)) (Block.ok.part holds20_58 0 1304 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part data20_56 293 3684) (Block.part data20_57 0 828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_56 293 3684 (by decide +kernel)) (Block.ok.part holds20_57 0 828 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_54 3952 25) (Block.add data20_55 (Block.part data20_56 0 293)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_54 3952 25 (by decide +kernel)) (Block.ok.add holds20_55 (Block.ok.part holds20_56 0 293 (by decide +kernel))))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_53 3536 441) (Block.part data20_54 0 3952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 3536 441 (by decide +kernel)) (Block.ok.part holds20_54 0 3952 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_52 3118 859) (Block.part data20_53 0 3536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 3118 859 (by decide +kernel)) (Block.ok.part holds20_53 0 3536 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_51 2656 1322) (Block.part data20_52 0 3118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 2656 1322 (by decide +kernel)) (Block.ok.part holds20_52 0 3118 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_50 2031 1946) (Block.part data20_51 0 2656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 2031 1946 (by decide +kernel)) (Block.ok.part holds20_51 0 2656 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_49 1483 2494) (Block.part data20_50 0 2031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 1483 2494 (by decide +kernel)) (Block.ok.part holds20_50 0 2031 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_48 854 3123) (Block.part data20_49 0 1483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 854 3123 (by decide +kernel)) (Block.ok.part holds20_49 0 1483 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_47 270 3708) (Block.part data20_48 0 854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 270 3708 (by decide +kernel)) (Block.ok.part holds20_48 0 854 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_45 3542 435) (Block.add data20_46 (Block.part data20_47 0 270)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 3542 435 (by decide +kernel)) (Block.ok.add holds20_46 (Block.ok.part holds20_47 0 270 (by decide +kernel))))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_44 2764 1213) (Block.part data20_45 0 3542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 2764 1213 (by decide +kernel)) (Block.ok.part holds20_45 0 3542 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_43 2080 1898) (Block.part data20_44 0 2764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 2080 1898 (by decide +kernel)) (Block.ok.part holds20_44 0 2764 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_42 1664 2313) (Block.part data20_43 0 2080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 1664 2313 (by decide +kernel)) (Block.ok.part holds20_43 0 2080 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_41 1161 2816) (Block.part data20_42 0 1664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 1161 2816 (by decide +kernel)) (Block.ok.part holds20_42 0 1664 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_40 684 3293) (Block.part data20_41 0 1161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 684 3293 (by decide +kernel)) (Block.ok.part holds20_41 0 1161 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_39 135 3843) (Block.part data20_40 0 684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 135 3843 (by decide +kernel)) (Block.ok.part holds20_40 0 684 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_37 3431 546) (Block.add data20_38 (Block.part data20_39 0 135)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 3431 546 (by decide +kernel)) (Block.ok.add holds20_38 (Block.ok.part holds20_39 0 135 (by decide +kernel))))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_36 2725 1252) (Block.part data20_37 0 3431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 2725 1252 (by decide +kernel)) (Block.ok.part holds20_37 0 3431 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_35 2131 1847) (Block.part data20_36 0 2725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 2131 1847 (by decide +kernel)) (Block.ok.part holds20_36 0 2725 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_34 1513 2464) (Block.part data20_35 0 2131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 1513 2464 (by decide +kernel)) (Block.ok.part holds20_35 0 2131 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_33 961 3016) (Block.part data20_34 0 1513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 961 3016 (by decide +kernel)) (Block.ok.part holds20_34 0 1513 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_32 315 3662) (Block.part data20_33 0 961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 315 3662 (by decide +kernel)) (Block.ok.part holds20_33 0 961 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_30 3736 241) (Block.add data20_31 (Block.part data20_32 0 315)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 3736 241 (by decide +kernel)) (Block.ok.add holds20_31 (Block.ok.part holds20_32 0 315 (by decide +kernel))))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_29 3210 767) (Block.part data20_30 0 3736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 3210 767 (by decide +kernel)) (Block.ok.part holds20_30 0 3736 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_28 2903 1074) (Block.part data20_29 0 3210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 2903 1074 (by decide +kernel)) (Block.ok.part holds20_29 0 3210 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_27 2483 1495) (Block.part data20_28 0 2903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 2483 1495 (by decide +kernel)) (Block.ok.part holds20_28 0 2903 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_26 2216 1761) (Block.part data20_27 0 2483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 2216 1761 (by decide +kernel)) (Block.ok.part holds20_27 0 2483 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_25 1866 2111) (Block.part data20_26 0 2216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 1866 2111 (by decide +kernel)) (Block.ok.part holds20_26 0 2216 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_24 1463 2514) (Block.part data20_25 0 1866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 1463 2514 (by decide +kernel)) (Block.ok.part holds20_25 0 1866 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_23 1029 2949) (Block.part data20_24 0 1463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 1029 2949 (by decide +kernel)) (Block.ok.part holds20_24 0 1463 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_22 759 3218) (Block.part data20_23 0 1029))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 759 3218 (by decide +kernel)) (Block.ok.part holds20_23 0 1029 (by decide +kernel)))
