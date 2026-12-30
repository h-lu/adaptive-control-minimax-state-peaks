module

public import PeakReview.Proofs.Edge16S095.Part00041

/-! Terminal root 16. The kernel checks every transition on 167,507 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S095
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3203)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3203 (by decide +kernel))

theorem holds19_58 : Block.ok 16 data19_58 :=
  Block.pass (b := (Block.add (Block.part data20_59 3151 819) data20_60)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_59 3151 819 (by decide +kernel)) holds20_60)

theorem holds19_57 : Block.ok 16 data19_57 :=
  Block.pass (b := (Block.add (Block.part data20_58 2309 1661) (Block.part data20_59 0 3151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_58 2309 1661 (by decide +kernel)) (Block.ok.part holds20_59 0 3151 (by decide +kernel)))

theorem holds19_56 : Block.ok 16 data19_56 :=
  Block.pass (b := (Block.add (Block.part data20_57 1690 2280) (Block.part data20_58 0 2309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_57 1690 2280 (by decide +kernel)) (Block.ok.part holds20_58 0 2309 (by decide +kernel)))

theorem holds19_55 : Block.ok 16 data19_55 :=
  Block.pass (b := (Block.add (Block.part data20_56 1135 2835) (Block.part data20_57 0 1690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_56 1135 2835 (by decide +kernel)) (Block.ok.part holds20_57 0 1690 (by decide +kernel)))

theorem holds19_54 : Block.ok 16 data19_54 :=
  Block.pass (b := (Block.add (Block.part data20_55 522 3448) (Block.part data20_56 0 1135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_55 522 3448 (by decide +kernel)) (Block.ok.part holds20_56 0 1135 (by decide +kernel)))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part data20_53 3772 198) (Block.add data20_54 (Block.part data20_55 0 522)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 3772 198 (by decide +kernel)) (Block.ok.add holds20_54 (Block.ok.part holds20_55 0 522 (by decide +kernel))))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_52 2986 984) (Block.part data20_53 0 3772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 2986 984 (by decide +kernel)) (Block.ok.part holds20_53 0 3772 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part data20_51 2170 1800) (Block.part data20_52 0 2986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 2170 1800 (by decide +kernel)) (Block.ok.part holds20_52 0 2986 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_50 1442 2528) (Block.part data20_51 0 2170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 1442 2528 (by decide +kernel)) (Block.ok.part holds20_51 0 2170 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_49 729 3241) (Block.part data20_50 0 1442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 729 3241 (by decide +kernel)) (Block.ok.part holds20_50 0 1442 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_48 11 3959) (Block.part data20_49 0 729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 11 3959 (by decide +kernel)) (Block.ok.part holds20_49 0 729 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_46 3449 521) (Block.add data20_47 (Block.part data20_48 0 11)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 3449 521 (by decide +kernel)) (Block.ok.add holds20_47 (Block.ok.part holds20_48 0 11 (by decide +kernel))))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_45 2966 1003) (Block.part data20_46 0 3449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 2966 1003 (by decide +kernel)) (Block.ok.part holds20_46 0 3449 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_44 2500 1470) (Block.part data20_45 0 2966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 2500 1470 (by decide +kernel)) (Block.ok.part holds20_45 0 2966 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_43 1971 1999) (Block.part data20_44 0 2500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 1971 1999 (by decide +kernel)) (Block.ok.part holds20_44 0 2500 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_42 1338 2632) (Block.part data20_43 0 1971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 1338 2632 (by decide +kernel)) (Block.ok.part holds20_43 0 1971 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_41 577 3393) (Block.part data20_42 0 1338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 577 3393 (by decide +kernel)) (Block.ok.part holds20_42 0 1338 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_40 183 3787) (Block.part data20_41 0 577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 183 3787 (by decide +kernel)) (Block.ok.part holds20_41 0 577 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_38 3703 267) (Block.add data20_39 (Block.part data20_40 0 183)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 3703 267 (by decide +kernel)) (Block.ok.add holds20_39 (Block.ok.part holds20_40 0 183 (by decide +kernel))))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_37 3341 629) (Block.part data20_38 0 3703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 3341 629 (by decide +kernel)) (Block.ok.part holds20_38 0 3703 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_36 3038 932) (Block.part data20_37 0 3341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 3038 932 (by decide +kernel)) (Block.ok.part holds20_37 0 3341 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_35 2791 1179) (Block.part data20_36 0 3038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 2791 1179 (by decide +kernel)) (Block.ok.part holds20_36 0 3038 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_34 2725 1245) (Block.part data20_35 0 2791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 2725 1245 (by decide +kernel)) (Block.ok.part holds20_35 0 2791 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_33 2815 1155) (Block.part data20_34 0 2725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 2815 1155 (by decide +kernel)) (Block.ok.part holds20_34 0 2725 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_32 2812 1158) (Block.part data20_33 0 2815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 2812 1158 (by decide +kernel)) (Block.ok.part holds20_33 0 2815 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_31 2982 988) (Block.part data20_32 0 2812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 2982 988 (by decide +kernel)) (Block.ok.part holds20_32 0 2812 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_30 3099 870) (Block.part data20_31 0 2982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 3099 870 (by decide +kernel)) (Block.ok.part holds20_31 0 2982 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_29 3259 711) (Block.part data20_30 0 3099))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 3259 711 (by decide +kernel)) (Block.ok.part holds20_30 0 3099 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_28 3554 416) (Block.part data20_29 0 3259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 3554 416 (by decide +kernel)) (Block.ok.part holds20_29 0 3259 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_27 3627 343) (Block.part data20_28 0 3554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 3627 343 (by decide +kernel)) (Block.ok.part holds20_28 0 3554 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_26 3708 262) (Block.part data20_27 0 3627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 3708 262 (by decide +kernel)) (Block.ok.part holds20_27 0 3627 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_25 3904 66) (Block.part data20_26 0 3708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 3904 66 (by decide +kernel)) (Block.ok.part holds20_26 0 3708 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.part data20_25 198 3706)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_25 198 3706 (by decide +kernel))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_24 401 3569) (Block.part data20_25 0 198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 401 3569 (by decide +kernel)) (Block.ok.part holds20_25 0 198 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_23 434 3536) (Block.part data20_24 0 401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 434 3536 (by decide +kernel)) (Block.ok.part holds20_24 0 401 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_22 370 3600) (Block.part data20_23 0 434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 370 3600 (by decide +kernel)) (Block.ok.part holds20_23 0 434 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_21 168 3802) (Block.part data20_22 0 370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 168 3802 (by decide +kernel)) (Block.ok.part holds20_22 0 370 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_20 58 3912) (Block.part data20_21 0 168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 58 3912 (by decide +kernel)) (Block.ok.part holds20_21 0 168 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_19 34 3936) (Block.part data20_20 0 58))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 34 3936 (by decide +kernel)) (Block.ok.part holds20_20 0 58 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_18 88 3882) (Block.part data20_19 0 34))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 88 3882 (by decide +kernel)) (Block.ok.part holds20_19 0 34 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_17 370 3600) (Block.part data20_18 0 88))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 370 3600 (by decide +kernel)) (Block.ok.part holds20_18 0 88 (by decide +kernel)))
