module

public import PeakReview.Proofs.Edge16S089.Part00034

/-! Terminal root 16. The kernel checks every transition on 167,654 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_77 : Block.ok 16 data19_77 :=
  Block.pass (b := (Block.add (Block.part data20_73 2841 1164) (Block.part data20_74 0 2506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_73 2841 1164 (by decide +kernel)) (Block.ok.part holds20_74 0 2506 (by decide +kernel)))

theorem holds19_76 : Block.ok 16 data19_76 :=
  Block.pass (b := (Block.add (Block.part data20_72 3172 833) (Block.part data20_73 0 2841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_72 3172 833 (by decide +kernel)) (Block.ok.part holds20_73 0 2841 (by decide +kernel)))

theorem holds19_75 : Block.ok 16 data19_75 :=
  Block.pass (b := (Block.add (Block.part data20_71 3455 551) (Block.part data20_72 0 3172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_71 3455 551 (by decide +kernel)) (Block.ok.part holds20_72 0 3172 (by decide +kernel)))

theorem holds19_74 : Block.ok 16 data19_74 :=
  Block.pass (b := (Block.add (Block.part data20_70 3685 320) (Block.part data20_71 0 3455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_70 3685 320 (by decide +kernel)) (Block.ok.part holds20_71 0 3455 (by decide +kernel)))

theorem holds19_73 : Block.ok 16 data19_73 :=
  Block.pass (b := (Block.part data20_70 0 3685)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_70 0 3685 (by decide +kernel))

theorem holds19_72 : Block.ok 16 data19_72 :=
  Block.pass (b := (Block.part data20_69 384 3621)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_69 384 3621 (by decide +kernel))

theorem holds19_71 : Block.ok 16 data19_71 :=
  Block.pass (b := (Block.add (Block.part data20_68 620 3385) (Block.part data20_69 0 384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_68 620 3385 (by decide +kernel)) (Block.ok.part holds20_69 0 384 (by decide +kernel)))

theorem holds19_70 : Block.ok 16 data19_70 :=
  Block.pass (b := (Block.add (Block.part data20_67 754 3251) (Block.part data20_68 0 620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_67 754 3251 (by decide +kernel)) (Block.ok.part holds20_68 0 620 (by decide +kernel)))

theorem holds19_69 : Block.ok 16 data19_69 :=
  Block.pass (b := (Block.add (Block.part data20_66 986 3020) (Block.part data20_67 0 754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_66 986 3020 (by decide +kernel)) (Block.ok.part holds20_67 0 754 (by decide +kernel)))

theorem holds19_68 : Block.ok 16 data19_68 :=
  Block.pass (b := (Block.add (Block.part data20_65 1279 2726) (Block.part data20_66 0 986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_65 1279 2726 (by decide +kernel)) (Block.ok.part holds20_66 0 986 (by decide +kernel)))

theorem holds19_67 : Block.ok 16 data19_67 :=
  Block.pass (b := (Block.add (Block.part data20_64 1584 2421) (Block.part data20_65 0 1279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_64 1584 2421 (by decide +kernel)) (Block.ok.part holds20_65 0 1279 (by decide +kernel)))

theorem holds19_66 : Block.ok 16 data19_66 :=
  Block.pass (b := (Block.add (Block.part data20_63 1760 2245) (Block.part data20_64 0 1584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_63 1760 2245 (by decide +kernel)) (Block.ok.part holds20_64 0 1584 (by decide +kernel)))

theorem holds19_65 : Block.ok 16 data19_65 :=
  Block.pass (b := (Block.add (Block.part data20_62 1913 2093) (Block.part data20_63 0 1760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_62 1913 2093 (by decide +kernel)) (Block.ok.part holds20_63 0 1760 (by decide +kernel)))

theorem holds19_64 : Block.ok 16 data19_64 :=
  Block.pass (b := (Block.add (Block.part data20_61 2100 1905) (Block.part data20_62 0 1913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_61 2100 1905 (by decide +kernel)) (Block.ok.part holds20_62 0 1913 (by decide +kernel)))

theorem holds19_63 : Block.ok 16 data19_63 :=
  Block.pass (b := (Block.add (Block.part data20_60 2293 1712) (Block.part data20_61 0 2100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_60 2293 1712 (by decide +kernel)) (Block.ok.part holds20_61 0 2100 (by decide +kernel)))

theorem holds19_62 : Block.ok 16 data19_62 :=
  Block.pass (b := (Block.add (Block.part data20_59 2342 1663) (Block.part data20_60 0 2293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_59 2342 1663 (by decide +kernel)) (Block.ok.part holds20_60 0 2293 (by decide +kernel)))

theorem holds19_61 : Block.ok 16 data19_61 :=
  Block.pass (b := (Block.add (Block.part data20_58 2471 1534) (Block.part data20_59 0 2342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_58 2471 1534 (by decide +kernel)) (Block.ok.part holds20_59 0 2342 (by decide +kernel)))

theorem holds19_60 : Block.ok 16 data19_60 :=
  Block.pass (b := (Block.add (Block.part data20_57 2666 1340) (Block.part data20_58 0 2471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_57 2666 1340 (by decide +kernel)) (Block.ok.part holds20_58 0 2471 (by decide +kernel)))

theorem holds19_59 : Block.ok 16 data19_59 :=
  Block.pass (b := (Block.add (Block.part data20_56 2606 1399) (Block.part data20_57 0 2666))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_56 2606 1399 (by decide +kernel)) (Block.ok.part holds20_57 0 2666 (by decide +kernel)))

theorem holds19_58 : Block.ok 16 data19_58 :=
  Block.pass (b := (Block.add (Block.part data20_55 2682 1323) (Block.part data20_56 0 2606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_55 2682 1323 (by decide +kernel)) (Block.ok.part holds20_56 0 2606 (by decide +kernel)))

theorem holds19_57 : Block.ok 16 data19_57 :=
  Block.pass (b := (Block.add (Block.part data20_54 2846 1159) (Block.part data20_55 0 2682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_54 2846 1159 (by decide +kernel)) (Block.ok.part holds20_55 0 2682 (by decide +kernel)))

theorem holds19_56 : Block.ok 16 data19_56 :=
  Block.pass (b := (Block.add (Block.part data20_53 3064 942) (Block.part data20_54 0 2846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 3064 942 (by decide +kernel)) (Block.ok.part holds20_54 0 2846 (by decide +kernel)))

theorem holds19_55 : Block.ok 16 data19_55 :=
  Block.pass (b := (Block.add (Block.part data20_52 3188 817) (Block.part data20_53 0 3064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 3188 817 (by decide +kernel)) (Block.ok.part holds20_53 0 3064 (by decide +kernel)))

theorem holds19_54 : Block.ok 16 data19_54 :=
  Block.pass (b := (Block.add (Block.part data20_51 3400 605) (Block.part data20_52 0 3188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 3400 605 (by decide +kernel)) (Block.ok.part holds20_52 0 3188 (by decide +kernel)))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part data20_50 3584 421) (Block.part data20_51 0 3400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 3584 421 (by decide +kernel)) (Block.ok.part holds20_51 0 3400 (by decide +kernel)))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_49 3816 189) (Block.part data20_50 0 3584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 3816 189 (by decide +kernel)) (Block.ok.part holds20_50 0 3584 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.part data20_49 164 3652)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_49 164 3652 (by decide +kernel))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_48 433 3573) (Block.part data20_49 0 164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 433 3573 (by decide +kernel)) (Block.ok.part holds20_49 0 164 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_47 669 3336) (Block.part data20_48 0 433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 669 3336 (by decide +kernel)) (Block.ok.part holds20_48 0 433 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_46 981 3024) (Block.part data20_47 0 669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 981 3024 (by decide +kernel)) (Block.ok.part holds20_47 0 669 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_45 1245 2760) (Block.part data20_46 0 981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 1245 2760 (by decide +kernel)) (Block.ok.part holds20_46 0 981 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_44 1523 2483) (Block.part data20_45 0 1245))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 1523 2483 (by decide +kernel)) (Block.ok.part holds20_45 0 1245 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_43 1838 2167) (Block.part data20_44 0 1523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 1838 2167 (by decide +kernel)) (Block.ok.part holds20_44 0 1523 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_42 2050 1955) (Block.part data20_43 0 1838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 2050 1955 (by decide +kernel)) (Block.ok.part holds20_43 0 1838 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_41 2261 1744) (Block.part data20_42 0 2050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 2261 1744 (by decide +kernel)) (Block.ok.part holds20_42 0 2050 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_40 2434 1571) (Block.part data20_41 0 2261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 2434 1571 (by decide +kernel)) (Block.ok.part holds20_41 0 2261 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_39 2596 1410) (Block.part data20_40 0 2434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 2596 1410 (by decide +kernel)) (Block.ok.part holds20_40 0 2434 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_38 2791 1214) (Block.part data20_39 0 2596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 2791 1214 (by decide +kernel)) (Block.ok.part holds20_39 0 2596 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_37 2890 1115) (Block.part data20_38 0 2791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 2890 1115 (by decide +kernel)) (Block.ok.part holds20_38 0 2791 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_36 3012 993) (Block.part data20_37 0 2890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 3012 993 (by decide +kernel)) (Block.ok.part holds20_37 0 2890 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_35 3035 971) (Block.part data20_36 0 3012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 3035 971 (by decide +kernel)) (Block.ok.part holds20_36 0 3012 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_34 3042 963) (Block.part data20_35 0 3035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 3042 963 (by decide +kernel)) (Block.ok.part holds20_35 0 3035 (by decide +kernel)))
