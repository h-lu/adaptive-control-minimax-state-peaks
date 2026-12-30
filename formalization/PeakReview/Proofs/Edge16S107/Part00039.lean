module

public import PeakReview.Proofs.Edge16S107.Part00033

/-! Terminal root 16. The kernel checks every transition on 145,038 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_56 : Block.ok 16 data19_56 :=
  Block.pass (b := (Block.add (Block.part data20_65 2546 1472) (Block.part data20_66 0 3476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_65 2546 1472 (by decide +kernel)) (Block.ok.part holds20_66 0 3476 (by decide +kernel)))

theorem holds19_55 : Block.ok 16 data19_55 :=
  Block.pass (b := (Block.add (Block.part data20_64 1672 2346) (Block.part data20_65 0 2546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_64 1672 2346 (by decide +kernel)) (Block.ok.part holds20_65 0 2546 (by decide +kernel)))

theorem holds19_54 : Block.ok 16 data19_54 :=
  Block.pass (b := (Block.add (Block.part data20_63 749 3270) (Block.part data20_64 0 1672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_63 749 3270 (by decide +kernel)) (Block.ok.part holds20_64 0 1672 (by decide +kernel)))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part data20_62 62 3956) (Block.part data20_63 0 749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_62 62 3956 (by decide +kernel)) (Block.ok.part holds20_63 0 749 (by decide +kernel)))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_60 3097 921) (Block.add data20_61 (Block.part data20_62 0 62)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_60 3097 921 (by decide +kernel)) (Block.ok.add holds20_61 (Block.ok.part holds20_62 0 62 (by decide +kernel))))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part data20_59 2357 1661) (Block.part data20_60 0 3097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_59 2357 1661 (by decide +kernel)) (Block.ok.part holds20_60 0 3097 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_58 1707 2312) (Block.part data20_59 0 2357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_58 1707 2312 (by decide +kernel)) (Block.ok.part holds20_59 0 2357 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_57 1025 2993) (Block.part data20_58 0 1707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_57 1025 2993 (by decide +kernel)) (Block.ok.part holds20_58 0 1707 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_56 313 3705) (Block.part data20_57 0 1025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_56 313 3705 (by decide +kernel)) (Block.ok.part holds20_57 0 1025 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_54 3702 316) (Block.add data20_55 (Block.part data20_56 0 313)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_54 3702 316 (by decide +kernel)) (Block.ok.add holds20_55 (Block.ok.part holds20_56 0 313 (by decide +kernel))))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_53 2986 1033) (Block.part data20_54 0 3702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 2986 1033 (by decide +kernel)) (Block.ok.part holds20_54 0 3702 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_52 2217 1801) (Block.part data20_53 0 2986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 2217 1801 (by decide +kernel)) (Block.ok.part holds20_53 0 2986 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_51 1592 2426) (Block.part data20_52 0 2217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 1592 2426 (by decide +kernel)) (Block.ok.part holds20_52 0 2217 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_50 853 3166) (Block.part data20_51 0 1592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 853 3166 (by decide +kernel)) (Block.ok.part holds20_51 0 1592 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_49 33 3985) (Block.part data20_50 0 853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 33 3985 (by decide +kernel)) (Block.ok.part holds20_50 0 853 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_47 3222 797) (Block.add data20_48 (Block.part data20_49 0 33)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 3222 797 (by decide +kernel)) (Block.ok.add holds20_48 (Block.ok.part holds20_49 0 33 (by decide +kernel))))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_46 2295 1723) (Block.part data20_47 0 3222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 2295 1723 (by decide +kernel)) (Block.ok.part holds20_47 0 3222 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_45 1579 2440) (Block.part data20_46 0 2295))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 1579 2440 (by decide +kernel)) (Block.ok.part holds20_46 0 2295 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_44 837 3181) (Block.part data20_45 0 1579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 837 3181 (by decide +kernel)) (Block.ok.part holds20_45 0 1579 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_43 93 3925) (Block.part data20_44 0 837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 93 3925 (by decide +kernel)) (Block.ok.part holds20_44 0 837 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_41 3363 655) (Block.add data20_42 (Block.part data20_43 0 93)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 3363 655 (by decide +kernel)) (Block.ok.add holds20_42 (Block.ok.part holds20_43 0 93 (by decide +kernel))))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_40 2764 1254) (Block.part data20_41 0 3363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 2764 1254 (by decide +kernel)) (Block.ok.part holds20_41 0 3363 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_39 2119 1900) (Block.part data20_40 0 2764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 2119 1900 (by decide +kernel)) (Block.ok.part holds20_40 0 2764 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_38 1352 2666) (Block.part data20_39 0 2119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 1352 2666 (by decide +kernel)) (Block.ok.part holds20_39 0 2119 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_37 671 3348) (Block.part data20_38 0 1352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 671 3348 (by decide +kernel)) (Block.ok.part holds20_38 0 1352 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_35 3692 326) (Block.add data20_36 (Block.part data20_37 0 671)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 3692 326 (by decide +kernel)) (Block.ok.add holds20_36 (Block.ok.part holds20_37 0 671 (by decide +kernel))))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_34 2926 1093) (Block.part data20_35 0 3692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 2926 1093 (by decide +kernel)) (Block.ok.part holds20_35 0 3692 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_33 2114 1904) (Block.part data20_34 0 2926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 2114 1904 (by decide +kernel)) (Block.ok.part holds20_34 0 2926 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_32 1272 2746) (Block.part data20_33 0 2114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 1272 2746 (by decide +kernel)) (Block.ok.part holds20_33 0 2114 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_31 677 3342) (Block.part data20_32 0 1272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 677 3342 (by decide +kernel)) (Block.ok.part holds20_32 0 1272 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_29 3950 69) (Block.add data20_30 (Block.part data20_31 0 677)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 3950 69 (by decide +kernel)) (Block.ok.add holds20_30 (Block.ok.part holds20_31 0 677 (by decide +kernel))))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_28 3110 908) (Block.part data20_29 0 3950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 3110 908 (by decide +kernel)) (Block.ok.part holds20_29 0 3950 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_27 2296 1722) (Block.part data20_28 0 3110))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 2296 1722 (by decide +kernel)) (Block.ok.part holds20_28 0 3110 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_26 1695 2324) (Block.part data20_27 0 2296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 1695 2324 (by decide +kernel)) (Block.ok.part holds20_27 0 2296 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_25 1024 2994) (Block.part data20_26 0 1695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 1024 2994 (by decide +kernel)) (Block.ok.part holds20_26 0 1695 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_24 379 3639) (Block.part data20_25 0 1024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 379 3639 (by decide +kernel)) (Block.ok.part holds20_25 0 1024 (by decide +kernel)))
