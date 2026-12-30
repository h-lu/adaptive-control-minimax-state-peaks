module

public import PeakReview.Proofs.Edge16S020.Part00034

/-! Terminal root 16. The kernel checks every transition on 167,290 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_23 761 3228) (Block.part data21_24 0 734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 761 3228 (by decide +kernel)) (Block.ok.part holds21_24 0 734 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_22 721 3268) (Block.part data21_23 0 761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 721 3268 (by decide +kernel)) (Block.ok.part holds21_23 0 761 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_21 735 3255) (Block.part data21_22 0 721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 735 3255 (by decide +kernel)) (Block.ok.part holds21_22 0 721 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_20 754 3235) (Block.part data21_21 0 735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 754 3235 (by decide +kernel)) (Block.ok.part holds21_21 0 735 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_19 806 3184) (Block.part data21_20 0 754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 806 3184 (by decide +kernel)) (Block.ok.part holds21_20 0 754 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_18 928 3061) (Block.part data21_19 0 806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 928 3061 (by decide +kernel)) (Block.ok.part holds21_19 0 806 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_17 1074 2915) (Block.part data21_18 0 928))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 1074 2915 (by decide +kernel)) (Block.ok.part holds21_18 0 928 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_16 1260 2730) (Block.part data21_17 0 1074))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 1260 2730 (by decide +kernel)) (Block.ok.part holds21_17 0 1074 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_15 1557 2432) (Block.part data21_16 0 1260))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 1557 2432 (by decide +kernel)) (Block.ok.part holds21_16 0 1260 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_14 2012 1978) (Block.part data21_15 0 1557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 2012 1978 (by decide +kernel)) (Block.ok.part holds21_15 0 1557 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_13 2512 1477) (Block.part data21_14 0 2012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2512 1477 (by decide +kernel)) (Block.ok.part holds21_14 0 2012 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_12 2906 1084) (Block.part data21_13 0 2512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 2906 1084 (by decide +kernel)) (Block.ok.part holds21_13 0 2512 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_11 3236 753) (Block.part data21_12 0 2906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 3236 753 (by decide +kernel)) (Block.ok.part holds21_12 0 2906 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_10 3468 521) (Block.part data21_11 0 3236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 3468 521 (by decide +kernel)) (Block.ok.part holds21_11 0 3236 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_9 3654 336) (Block.part data21_10 0 3468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3654 336 (by decide +kernel)) (Block.ok.part holds21_10 0 3468 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_8 3884 105) (Block.part data21_9 0 3654))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3884 105 (by decide +kernel)) (Block.ok.part holds21_9 0 3654 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.part data21_8 183 3701)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 183 3701 (by decide +kernel))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_7 602 3388) (Block.part data21_8 0 183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 602 3388 (by decide +kernel)) (Block.ok.part holds21_8 0 183 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 1016 2973) (Block.part data21_7 0 602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1016 2973 (by decide +kernel)) (Block.ok.part holds21_7 0 602 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 1485 2504) (Block.part data21_6 0 1016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 1485 2504 (by decide +kernel)) (Block.ok.part holds21_6 0 1016 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 2062 1928) (Block.part data21_5 0 1485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2062 1928 (by decide +kernel)) (Block.ok.part holds21_5 0 1485 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 2586 1403) (Block.part data21_4 0 2062))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2586 1403 (by decide +kernel)) (Block.ok.part holds21_4 0 2062 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 3057 933) (Block.part data21_3 0 2586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3057 933 (by decide +kernel)) (Block.ok.part holds21_3 0 2586 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 3439 550) (Block.part data21_2 0 3057))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3439 550 (by decide +kernel)) (Block.ok.part holds21_2 0 3057 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3714 275) (Block.part data21_1 0 3439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3714 275 (by decide +kernel)) (Block.ok.part holds21_1 0 3439 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3714)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3714 (by decide +kernel))

theorem holds19_72 : Block.ok 16 data19_72 :=
  Block.pass (b := (Block.part data20_81 85 3899)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_81 85 3899 (by decide +kernel))

theorem holds19_71 : Block.ok 16 data19_71 :=
  Block.pass (b := (Block.add (Block.part data20_80 9 3974) (Block.part data20_81 0 85))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_80 9 3974 (by decide +kernel)) (Block.ok.part holds20_81 0 85 (by decide +kernel)))

theorem holds19_70 : Block.ok 16 data19_70 :=
  Block.pass (b := (Block.add (Block.part data20_78 3854 129) (Block.add data20_79 (Block.part data20_80 0 9)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_78 3854 129 (by decide +kernel)) (Block.ok.add holds20_79 (Block.ok.part holds20_80 0 9 (by decide +kernel))))

theorem holds19_69 : Block.ok 16 data19_69 :=
  Block.pass (b := (Block.add (Block.part data20_77 3552 431) (Block.part data20_78 0 3854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_77 3552 431 (by decide +kernel)) (Block.ok.part holds20_78 0 3854 (by decide +kernel)))

theorem holds19_68 : Block.ok 16 data19_68 :=
  Block.pass (b := (Block.add (Block.part data20_76 3191 793) (Block.part data20_77 0 3552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_76 3191 793 (by decide +kernel)) (Block.ok.part holds20_77 0 3552 (by decide +kernel)))

theorem holds19_67 : Block.ok 16 data19_67 :=
  Block.pass (b := (Block.add (Block.part data20_75 2667 1316) (Block.part data20_76 0 3191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_75 2667 1316 (by decide +kernel)) (Block.ok.part holds20_76 0 3191 (by decide +kernel)))

theorem holds19_66 : Block.ok 16 data19_66 :=
  Block.pass (b := (Block.add (Block.part data20_74 2232 1751) (Block.part data20_75 0 2667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_74 2232 1751 (by decide +kernel)) (Block.ok.part holds20_75 0 2667 (by decide +kernel)))

theorem holds19_65 : Block.ok 16 data19_65 :=
  Block.pass (b := (Block.add (Block.part data20_73 1876 2108) (Block.part data20_74 0 2232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_73 1876 2108 (by decide +kernel)) (Block.ok.part holds20_74 0 2232 (by decide +kernel)))

theorem holds19_64 : Block.ok 16 data19_64 :=
  Block.pass (b := (Block.add (Block.part data20_72 1494 2489) (Block.part data20_73 0 1876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_72 1494 2489 (by decide +kernel)) (Block.ok.part holds20_73 0 1876 (by decide +kernel)))

theorem holds19_63 : Block.ok 16 data19_63 :=
  Block.pass (b := (Block.add (Block.part data20_71 1072 2912) (Block.part data20_72 0 1494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_71 1072 2912 (by decide +kernel)) (Block.ok.part holds20_72 0 1494 (by decide +kernel)))

theorem holds19_62 : Block.ok 16 data19_62 :=
  Block.pass (b := (Block.add (Block.part data20_70 619 3364) (Block.part data20_71 0 1072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_70 619 3364 (by decide +kernel)) (Block.ok.part holds20_71 0 1072 (by decide +kernel)))

theorem holds19_61 : Block.ok 16 data19_61 :=
  Block.pass (b := (Block.add (Block.part data20_69 218 3765) (Block.part data20_70 0 619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_69 218 3765 (by decide +kernel)) (Block.ok.part holds20_70 0 619 (by decide +kernel)))

theorem holds19_60 : Block.ok 16 data19_60 :=
  Block.pass (b := (Block.add (Block.part data20_67 3829 154) (Block.add data20_68 (Block.part data20_69 0 218)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_67 3829 154 (by decide +kernel)) (Block.ok.add holds20_68 (Block.ok.part holds20_69 0 218 (by decide +kernel))))

theorem holds19_59 : Block.ok 16 data19_59 :=
  Block.pass (b := (Block.add (Block.part data20_66 3273 710) (Block.part data20_67 0 3829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_66 3273 710 (by decide +kernel)) (Block.ok.part holds20_67 0 3829 (by decide +kernel)))

theorem holds19_58 : Block.ok 16 data19_58 :=
  Block.pass (b := (Block.add (Block.part data20_65 2663 1321) (Block.part data20_66 0 3273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_65 2663 1321 (by decide +kernel)) (Block.ok.part holds20_66 0 3273 (by decide +kernel)))

theorem holds19_57 : Block.ok 16 data19_57 :=
  Block.pass (b := (Block.add (Block.part data20_64 2102 1881) (Block.part data20_65 0 2663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_64 2102 1881 (by decide +kernel)) (Block.ok.part holds20_65 0 2663 (by decide +kernel)))
