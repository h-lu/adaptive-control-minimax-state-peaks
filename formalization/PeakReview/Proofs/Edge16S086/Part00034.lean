module

public import PeakReview.Proofs.Edge16S086.Part00027

/-! Terminal root 16. The kernel checks every transition on 168,597 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_75 : Block.ok 16 data19_75 :=
  Block.pass (b := (Block.add (Block.part data20_77 895 3120) (Block.part data20_78 0 713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_77 895 3120 (by decide +kernel)) (Block.ok.part holds20_78 0 713 (by decide +kernel)))

theorem holds19_74 : Block.ok 16 data19_74 :=
  Block.pass (b := (Block.add (Block.part data20_76 832 3182) (Block.part data20_77 0 895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_76 832 3182 (by decide +kernel)) (Block.ok.part holds20_77 0 895 (by decide +kernel)))

theorem holds19_73 : Block.ok 16 data19_73 :=
  Block.pass (b := (Block.add (Block.part data20_75 868 3146) (Block.part data20_76 0 832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_75 868 3146 (by decide +kernel)) (Block.ok.part holds20_76 0 832 (by decide +kernel)))

theorem holds19_72 : Block.ok 16 data19_72 :=
  Block.pass (b := (Block.add (Block.part data20_74 781 3234) (Block.part data20_75 0 868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_74 781 3234 (by decide +kernel)) (Block.ok.part holds20_75 0 868 (by decide +kernel)))

theorem holds19_71 : Block.ok 16 data19_71 :=
  Block.pass (b := (Block.add (Block.part data20_73 641 3373) (Block.part data20_74 0 781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_73 641 3373 (by decide +kernel)) (Block.ok.part holds20_74 0 781 (by decide +kernel)))

theorem holds19_70 : Block.ok 16 data19_70 :=
  Block.pass (b := (Block.add (Block.part data20_72 488 3526) (Block.part data20_73 0 641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_72 488 3526 (by decide +kernel)) (Block.ok.part holds20_73 0 641 (by decide +kernel)))

theorem holds19_69 : Block.ok 16 data19_69 :=
  Block.pass (b := (Block.add (Block.part data20_71 509 3506) (Block.part data20_72 0 488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_71 509 3506 (by decide +kernel)) (Block.ok.part holds20_72 0 488 (by decide +kernel)))

theorem holds19_68 : Block.ok 16 data19_68 :=
  Block.pass (b := (Block.add (Block.part data20_70 428 3586) (Block.part data20_71 0 509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_70 428 3586 (by decide +kernel)) (Block.ok.part holds20_71 0 509 (by decide +kernel)))

theorem holds19_67 : Block.ok 16 data19_67 :=
  Block.pass (b := (Block.add (Block.part data20_69 312 3703) (Block.part data20_70 0 428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_69 312 3703 (by decide +kernel)) (Block.ok.part holds20_70 0 428 (by decide +kernel)))

theorem holds19_66 : Block.ok 16 data19_66 :=
  Block.pass (b := (Block.add (Block.part data20_68 165 3849) (Block.part data20_69 0 312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_68 165 3849 (by decide +kernel)) (Block.ok.part holds20_69 0 312 (by decide +kernel)))

theorem holds19_65 : Block.ok 16 data19_65 :=
  Block.pass (b := (Block.add (Block.part data20_67 110 3904) (Block.part data20_68 0 165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_67 110 3904 (by decide +kernel)) (Block.ok.part holds20_68 0 165 (by decide +kernel)))

theorem holds19_64 : Block.ok 16 data19_64 :=
  Block.pass (b := (Block.add (Block.part data20_65 4003 11) (Block.add data20_66 (Block.part data20_67 0 110)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_65 4003 11 (by decide +kernel)) (Block.ok.add holds20_66 (Block.ok.part holds20_67 0 110 (by decide +kernel))))

theorem holds19_63 : Block.ok 16 data19_63 :=
  Block.pass (b := (Block.add (Block.part data20_64 3882 132) (Block.part data20_65 0 4003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_64 3882 132 (by decide +kernel)) (Block.ok.part holds20_65 0 4003 (by decide +kernel)))

theorem holds19_62 : Block.ok 16 data19_62 :=
  Block.pass (b := (Block.add (Block.part data20_63 3732 283) (Block.part data20_64 0 3882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_63 3732 283 (by decide +kernel)) (Block.ok.part holds20_64 0 3882 (by decide +kernel)))

theorem holds19_61 : Block.ok 16 data19_61 :=
  Block.pass (b := (Block.add (Block.part data20_62 3659 355) (Block.part data20_63 0 3732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_62 3659 355 (by decide +kernel)) (Block.ok.part holds20_63 0 3732 (by decide +kernel)))

theorem holds19_60 : Block.ok 16 data19_60 :=
  Block.pass (b := (Block.add (Block.part data20_61 3584 431) (Block.part data20_62 0 3659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_61 3584 431 (by decide +kernel)) (Block.ok.part holds20_62 0 3659 (by decide +kernel)))

theorem holds19_59 : Block.ok 16 data19_59 :=
  Block.pass (b := (Block.add (Block.part data20_60 3426 588) (Block.part data20_61 0 3584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_60 3426 588 (by decide +kernel)) (Block.ok.part holds20_61 0 3584 (by decide +kernel)))

theorem holds19_58 : Block.ok 16 data19_58 :=
  Block.pass (b := (Block.add (Block.part data20_59 3368 646) (Block.part data20_60 0 3426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_59 3368 646 (by decide +kernel)) (Block.ok.part holds20_60 0 3426 (by decide +kernel)))

theorem holds19_57 : Block.ok 16 data19_57 :=
  Block.pass (b := (Block.add (Block.part data20_58 3248 767) (Block.part data20_59 0 3368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_58 3248 767 (by decide +kernel)) (Block.ok.part holds20_59 0 3368 (by decide +kernel)))

theorem holds19_56 : Block.ok 16 data19_56 :=
  Block.pass (b := (Block.add (Block.part data20_57 3081 933) (Block.part data20_58 0 3248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_57 3081 933 (by decide +kernel)) (Block.ok.part holds20_58 0 3248 (by decide +kernel)))

theorem holds19_55 : Block.ok 16 data19_55 :=
  Block.pass (b := (Block.add (Block.part data20_56 2916 1098) (Block.part data20_57 0 3081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_56 2916 1098 (by decide +kernel)) (Block.ok.part holds20_57 0 3081 (by decide +kernel)))

theorem holds19_54 : Block.ok 16 data19_54 :=
  Block.pass (b := (Block.add (Block.part data20_55 2964 1051) (Block.part data20_56 0 2916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_55 2964 1051 (by decide +kernel)) (Block.ok.part holds20_56 0 2916 (by decide +kernel)))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part data20_54 2867 1147) (Block.part data20_55 0 2964))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_54 2867 1147 (by decide +kernel)) (Block.ok.part holds20_55 0 2964 (by decide +kernel)))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_53 2711 1304) (Block.part data20_54 0 2867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 2711 1304 (by decide +kernel)) (Block.ok.part holds20_54 0 2867 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part data20_52 2584 1430) (Block.part data20_53 0 2711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 2584 1430 (by decide +kernel)) (Block.ok.part holds20_53 0 2711 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_51 2500 1514) (Block.part data20_52 0 2584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 2500 1514 (by decide +kernel)) (Block.ok.part holds20_52 0 2584 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_50 2211 1804) (Block.part data20_51 0 2500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 2211 1804 (by decide +kernel)) (Block.ok.part holds20_51 0 2500 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_49 1997 2017) (Block.part data20_50 0 2211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 1997 2017 (by decide +kernel)) (Block.ok.part holds20_50 0 2211 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_48 1847 2167) (Block.part data20_49 0 1997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 1847 2167 (by decide +kernel)) (Block.ok.part holds20_49 0 1997 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_47 1775 2240) (Block.part data20_48 0 1847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 1775 2240 (by decide +kernel)) (Block.ok.part holds20_48 0 1847 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_46 1707 2307) (Block.part data20_47 0 1775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 1707 2307 (by decide +kernel)) (Block.ok.part holds20_47 0 1775 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_45 1607 2408) (Block.part data20_46 0 1707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 1607 2408 (by decide +kernel)) (Block.ok.part holds20_46 0 1707 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_44 1427 2587) (Block.part data20_45 0 1607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 1427 2587 (by decide +kernel)) (Block.ok.part holds20_45 0 1607 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_43 1321 2693) (Block.part data20_44 0 1427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 1321 2693 (by decide +kernel)) (Block.ok.part holds20_44 0 1427 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_42 1153 2862) (Block.part data20_43 0 1321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 1153 2862 (by decide +kernel)) (Block.ok.part holds20_43 0 1321 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_41 1043 2971) (Block.part data20_42 0 1153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 1043 2971 (by decide +kernel)) (Block.ok.part holds20_42 0 1153 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_40 942 3072) (Block.part data20_41 0 1043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 942 3072 (by decide +kernel)) (Block.ok.part holds20_41 0 1043 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_39 808 3207) (Block.part data20_40 0 942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 808 3207 (by decide +kernel)) (Block.ok.part holds20_40 0 942 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_38 721 3293) (Block.part data20_39 0 808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 721 3293 (by decide +kernel)) (Block.ok.part holds20_39 0 808 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_37 599 3416) (Block.part data20_38 0 721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 599 3416 (by decide +kernel)) (Block.ok.part holds20_38 0 721 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_36 597 3417) (Block.part data20_37 0 599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 597 3417 (by decide +kernel)) (Block.ok.part holds20_37 0 599 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_35 552 3462) (Block.part data20_36 0 597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 552 3462 (by decide +kernel)) (Block.ok.part holds20_36 0 597 (by decide +kernel)))
