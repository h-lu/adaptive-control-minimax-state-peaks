module

public import PeakReview.Proofs.Edge16S069.Part00040

/-! Terminal root 16. The kernel checks every transition on 167,480 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.part data20_8 290 3536)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_8 290 3536 (by decide +kernel))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_7 841 3132) (Block.part data20_8 0 290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 841 3132 (by decide +kernel)) (Block.ok.part holds20_8 0 290 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 1437 2537) (Block.part data20_7 0 841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1437 2537 (by decide +kernel)) (Block.ok.part holds20_7 0 841 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 1760 2214) (Block.part data20_6 0 1437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1760 2214 (by decide +kernel)) (Block.ok.part holds20_6 0 1437 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 2020 1953) (Block.part data20_5 0 1760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 2020 1953 (by decide +kernel)) (Block.ok.part holds20_5 0 1760 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 2232 1742) (Block.part data20_4 0 2020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2232 1742 (by decide +kernel)) (Block.ok.part holds20_4 0 2020 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 2559 1414) (Block.part data20_3 0 2232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2559 1414 (by decide +kernel)) (Block.ok.part holds20_3 0 2232 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 3046 928) (Block.part data20_2 0 2559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3046 928 (by decide +kernel)) (Block.ok.part holds20_2 0 2559 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3523 450) (Block.part data20_1 0 3046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3523 450 (by decide +kernel)) (Block.ok.part holds20_1 0 3046 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3523)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3523 (by decide +kernel))

theorem holds18_64 : Block.ok 16 data18_64 :=
  Block.pass (b := (Block.add (Block.part data19_68 3524 504) data19_69)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_68 3524 504 (by decide +kernel)) holds19_69)

theorem holds18_63 : Block.ok 16 data18_63 :=
  Block.pass (b := (Block.add (Block.part data19_67 2971 1057) (Block.part data19_68 0 3524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_67 2971 1057 (by decide +kernel)) (Block.ok.part holds19_68 0 3524 (by decide +kernel)))

theorem holds18_62 : Block.ok 16 data18_62 :=
  Block.pass (b := (Block.add (Block.part data19_66 2442 1586) (Block.part data19_67 0 2971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_66 2442 1586 (by decide +kernel)) (Block.ok.part holds19_67 0 2971 (by decide +kernel)))

theorem holds18_61 : Block.ok 16 data18_61 :=
  Block.pass (b := (Block.add (Block.part data19_65 1928 2100) (Block.part data19_66 0 2442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_65 1928 2100 (by decide +kernel)) (Block.ok.part holds19_66 0 2442 (by decide +kernel)))

theorem holds18_60 : Block.ok 16 data18_60 :=
  Block.pass (b := (Block.add (Block.part data19_64 1477 2550) (Block.part data19_65 0 1928))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_64 1477 2550 (by decide +kernel)) (Block.ok.part holds19_65 0 1928 (by decide +kernel)))

theorem holds18_59 : Block.ok 16 data18_59 :=
  Block.pass (b := (Block.add (Block.part data19_63 1169 2859) (Block.part data19_64 0 1477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_63 1169 2859 (by decide +kernel)) (Block.ok.part holds19_64 0 1477 (by decide +kernel)))

theorem holds18_58 : Block.ok 16 data18_58 :=
  Block.pass (b := (Block.add (Block.part data19_62 789 3239) (Block.part data19_63 0 1169))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_62 789 3239 (by decide +kernel)) (Block.ok.part holds19_63 0 1169 (by decide +kernel)))

theorem holds18_57 : Block.ok 16 data18_57 :=
  Block.pass (b := (Block.add (Block.part data19_61 325 3703) (Block.part data19_62 0 789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_61 325 3703 (by decide +kernel)) (Block.ok.part holds19_62 0 789 (by decide +kernel)))

theorem holds18_56 : Block.ok 16 data18_56 :=
  Block.pass (b := (Block.add (Block.part data19_59 3857 171) (Block.add data19_60 (Block.part data19_61 0 325)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_59 3857 171 (by decide +kernel)) (Block.ok.add holds19_60 (Block.ok.part holds19_61 0 325 (by decide +kernel))))

theorem holds18_55 : Block.ok 16 data18_55 :=
  Block.pass (b := (Block.add (Block.part data19_58 3210 817) (Block.part data19_59 0 3857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_58 3210 817 (by decide +kernel)) (Block.ok.part holds19_59 0 3857 (by decide +kernel)))

theorem holds18_54 : Block.ok 16 data18_54 :=
  Block.pass (b := (Block.add (Block.part data19_57 2530 1498) (Block.part data19_58 0 3210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_57 2530 1498 (by decide +kernel)) (Block.ok.part holds19_58 0 3210 (by decide +kernel)))

theorem holds18_53 : Block.ok 16 data18_53 :=
  Block.pass (b := (Block.add (Block.part data19_56 1933 2095) (Block.part data19_57 0 2530))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_56 1933 2095 (by decide +kernel)) (Block.ok.part holds19_57 0 2530 (by decide +kernel)))

theorem holds18_52 : Block.ok 16 data18_52 :=
  Block.pass (b := (Block.add (Block.part data19_55 1415 2613) (Block.part data19_56 0 1933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_55 1415 2613 (by decide +kernel)) (Block.ok.part holds19_56 0 1933 (by decide +kernel)))

theorem holds18_51 : Block.ok 16 data18_51 :=
  Block.pass (b := (Block.add (Block.part data19_54 868 3160) (Block.part data19_55 0 1415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_54 868 3160 (by decide +kernel)) (Block.ok.part holds19_55 0 1415 (by decide +kernel)))

theorem holds18_50 : Block.ok 16 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_53 241 3787) (Block.part data19_54 0 868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_53 241 3787 (by decide +kernel)) (Block.ok.part holds19_54 0 868 (by decide +kernel)))

theorem holds18_49 : Block.ok 16 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_51 3744 284) (Block.add data19_52 (Block.part data19_53 0 241)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 3744 284 (by decide +kernel)) (Block.ok.add holds19_52 (Block.ok.part holds19_53 0 241 (by decide +kernel))))

theorem holds18_48 : Block.ok 16 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_50 3121 907) (Block.part data19_51 0 3744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 3121 907 (by decide +kernel)) (Block.ok.part holds19_51 0 3744 (by decide +kernel)))

theorem holds18_47 : Block.ok 16 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_49 2588 1440) (Block.part data19_50 0 3121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 2588 1440 (by decide +kernel)) (Block.ok.part holds19_50 0 3121 (by decide +kernel)))

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_48 2337 1691) (Block.part data19_49 0 2588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 2337 1691 (by decide +kernel)) (Block.ok.part holds19_49 0 2588 (by decide +kernel)))

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_47 2013 2015) (Block.part data19_48 0 2337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 2013 2015 (by decide +kernel)) (Block.ok.part holds19_48 0 2337 (by decide +kernel)))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_46 1619 2408) (Block.part data19_47 0 2013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 1619 2408 (by decide +kernel)) (Block.ok.part holds19_47 0 2013 (by decide +kernel)))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_45 1212 2816) (Block.part data19_46 0 1619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 1212 2816 (by decide +kernel)) (Block.ok.part holds19_46 0 1619 (by decide +kernel)))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_44 871 3157) (Block.part data19_45 0 1212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 871 3157 (by decide +kernel)) (Block.ok.part holds19_45 0 1212 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_43 424 3604) (Block.part data19_44 0 871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 424 3604 (by decide +kernel)) (Block.ok.part holds19_44 0 871 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_42 22 4006) (Block.part data19_43 0 424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 22 4006 (by decide +kernel)) (Block.ok.part holds19_43 0 424 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_40 3646 381) (Block.add data19_41 (Block.part data19_42 0 22)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 3646 381 (by decide +kernel)) (Block.ok.add holds19_41 (Block.ok.part holds19_42 0 22 (by decide +kernel))))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_39 3230 798) (Block.part data19_40 0 3646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 3230 798 (by decide +kernel)) (Block.ok.part holds19_40 0 3646 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_38 2803 1225) (Block.part data19_39 0 3230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 2803 1225 (by decide +kernel)) (Block.ok.part holds19_39 0 3230 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_37 2333 1695) (Block.part data19_38 0 2803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 2333 1695 (by decide +kernel)) (Block.ok.part holds19_38 0 2803 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_36 1905 2123) (Block.part data19_37 0 2333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 1905 2123 (by decide +kernel)) (Block.ok.part holds19_37 0 2333 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_35 1378 2649) (Block.part data19_36 0 1905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 1378 2649 (by decide +kernel)) (Block.ok.part holds19_36 0 1905 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_34 970 3058) (Block.part data19_35 0 1378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 970 3058 (by decide +kernel)) (Block.ok.part holds19_35 0 1378 (by decide +kernel)))
