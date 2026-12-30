module

public import PeakReview.Proofs.Edge16S075.Part00041

/-! Terminal root 16. The kernel checks every transition on 168,556 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_2 233 3764) (Block.part data21_3 0 136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 233 3764 (by decide +kernel)) (Block.ok.part holds21_3 0 136 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 234 3763) (Block.part data21_2 0 233))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 234 3763 (by decide +kernel)) (Block.ok.part holds21_2 0 233 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 234 (by decide +kernel)))

theorem holds19_67 : Block.ok 16 data19_67 :=
  Block.pass (b := (Block.add (Block.part data20_68 3826 176) data20_69)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_68 3826 176 (by decide +kernel)) holds20_69)

theorem holds19_66 : Block.ok 16 data19_66 :=
  Block.pass (b := (Block.add (Block.part data20_67 3705 298) (Block.part data20_68 0 3826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_67 3705 298 (by decide +kernel)) (Block.ok.part holds20_68 0 3826 (by decide +kernel)))

theorem holds19_65 : Block.ok 16 data19_65 :=
  Block.pass (b := (Block.add (Block.part data20_66 3433 569) (Block.part data20_67 0 3705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_66 3433 569 (by decide +kernel)) (Block.ok.part holds20_67 0 3705 (by decide +kernel)))

theorem holds19_64 : Block.ok 16 data19_64 :=
  Block.pass (b := (Block.add (Block.part data20_65 3310 693) (Block.part data20_66 0 3433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_65 3310 693 (by decide +kernel)) (Block.ok.part holds20_66 0 3433 (by decide +kernel)))

theorem holds19_63 : Block.ok 16 data19_63 :=
  Block.pass (b := (Block.add (Block.part data20_64 3139 863) (Block.part data20_65 0 3310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_64 3139 863 (by decide +kernel)) (Block.ok.part holds20_65 0 3310 (by decide +kernel)))

theorem holds19_62 : Block.ok 16 data19_62 :=
  Block.pass (b := (Block.add (Block.part data20_63 2881 1122) (Block.part data20_64 0 3139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_63 2881 1122 (by decide +kernel)) (Block.ok.part holds20_64 0 3139 (by decide +kernel)))

theorem holds19_61 : Block.ok 16 data19_61 :=
  Block.pass (b := (Block.add (Block.part data20_62 2714 1288) (Block.part data20_63 0 2881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_62 2714 1288 (by decide +kernel)) (Block.ok.part holds20_63 0 2881 (by decide +kernel)))

theorem holds19_60 : Block.ok 16 data19_60 :=
  Block.pass (b := (Block.add (Block.part data20_61 2489 1514) (Block.part data20_62 0 2714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_61 2489 1514 (by decide +kernel)) (Block.ok.part holds20_62 0 2714 (by decide +kernel)))

theorem holds19_59 : Block.ok 16 data19_59 :=
  Block.pass (b := (Block.add (Block.part data20_60 2162 1840) (Block.part data20_61 0 2489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_60 2162 1840 (by decide +kernel)) (Block.ok.part holds20_61 0 2489 (by decide +kernel)))

theorem holds19_58 : Block.ok 16 data19_58 :=
  Block.pass (b := (Block.add (Block.part data20_59 1730 2273) (Block.part data20_60 0 2162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_59 1730 2273 (by decide +kernel)) (Block.ok.part holds20_60 0 2162 (by decide +kernel)))

theorem holds19_57 : Block.ok 16 data19_57 :=
  Block.pass (b := (Block.add (Block.part data20_58 1365 2637) (Block.part data20_59 0 1730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_58 1365 2637 (by decide +kernel)) (Block.ok.part holds20_59 0 1730 (by decide +kernel)))

theorem holds19_56 : Block.ok 16 data19_56 :=
  Block.pass (b := (Block.add (Block.part data20_57 1073 2929) (Block.part data20_58 0 1365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_57 1073 2929 (by decide +kernel)) (Block.ok.part holds20_58 0 1365 (by decide +kernel)))

theorem holds19_55 : Block.ok 16 data19_55 :=
  Block.pass (b := (Block.add (Block.part data20_56 897 3106) (Block.part data20_57 0 1073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_56 897 3106 (by decide +kernel)) (Block.ok.part holds20_57 0 1073 (by decide +kernel)))

theorem holds19_54 : Block.ok 16 data19_54 :=
  Block.pass (b := (Block.add (Block.part data20_55 736 3266) (Block.part data20_56 0 897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_55 736 3266 (by decide +kernel)) (Block.ok.part holds20_56 0 897 (by decide +kernel)))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part data20_54 659 3344) (Block.part data20_55 0 736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_54 659 3344 (by decide +kernel)) (Block.ok.part holds20_55 0 736 (by decide +kernel)))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_53 523 3479) (Block.part data20_54 0 659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 523 3479 (by decide +kernel)) (Block.ok.part holds20_54 0 659 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part data20_52 348 3655) (Block.part data20_53 0 523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 348 3655 (by decide +kernel)) (Block.ok.part holds20_53 0 523 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_51 149 3853) (Block.part data20_52 0 348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 149 3853 (by decide +kernel)) (Block.ok.part holds20_52 0 348 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_50 51 3952) (Block.part data20_51 0 149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 51 3952 (by decide +kernel)) (Block.ok.part holds20_51 0 149 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_48 3863 140) (Block.add data20_49 (Block.part data20_50 0 51)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 3863 140 (by decide +kernel)) (Block.ok.add holds20_49 (Block.ok.part holds20_50 0 51 (by decide +kernel))))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_47 3670 332) (Block.part data20_48 0 3863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 3670 332 (by decide +kernel)) (Block.ok.part holds20_48 0 3863 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_46 3513 489) (Block.part data20_47 0 3670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 3513 489 (by decide +kernel)) (Block.ok.part holds20_47 0 3670 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_45 3383 620) (Block.part data20_46 0 3513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 3383 620 (by decide +kernel)) (Block.ok.part holds20_46 0 3513 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_44 3339 663) (Block.part data20_45 0 3383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 3339 663 (by decide +kernel)) (Block.ok.part holds20_45 0 3383 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_43 3304 699) (Block.part data20_44 0 3339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 3304 699 (by decide +kernel)) (Block.ok.part holds20_44 0 3339 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_42 3200 802) (Block.part data20_43 0 3304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 3200 802 (by decide +kernel)) (Block.ok.part holds20_43 0 3304 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_41 3096 907) (Block.part data20_42 0 3200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 3096 907 (by decide +kernel)) (Block.ok.part holds20_42 0 3200 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_40 2967 1035) (Block.part data20_41 0 3096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 2967 1035 (by decide +kernel)) (Block.ok.part holds20_41 0 3096 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_39 2783 1220) (Block.part data20_40 0 2967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 2783 1220 (by decide +kernel)) (Block.ok.part holds20_40 0 2967 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_38 2544 1458) (Block.part data20_39 0 2783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 2544 1458 (by decide +kernel)) (Block.ok.part holds20_39 0 2783 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_37 2397 1606) (Block.part data20_38 0 2544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 2397 1606 (by decide +kernel)) (Block.ok.part holds20_38 0 2544 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_36 2235 1767) (Block.part data20_37 0 2397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 2235 1767 (by decide +kernel)) (Block.ok.part holds20_37 0 2397 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_35 2131 1871) (Block.part data20_36 0 2235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 2131 1871 (by decide +kernel)) (Block.ok.part holds20_36 0 2235 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_34 2031 1972) (Block.part data20_35 0 2131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 2031 1972 (by decide +kernel)) (Block.ok.part holds20_35 0 2131 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_33 1953 2049) (Block.part data20_34 0 2031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 1953 2049 (by decide +kernel)) (Block.ok.part holds20_34 0 2031 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_32 1963 2040) (Block.part data20_33 0 1953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 1963 2040 (by decide +kernel)) (Block.ok.part holds20_33 0 1953 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_31 1958 2044) (Block.part data20_32 0 1963))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 1958 2044 (by decide +kernel)) (Block.ok.part holds20_32 0 1963 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_30 2058 1945) (Block.part data20_31 0 1958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 2058 1945 (by decide +kernel)) (Block.ok.part holds20_31 0 1958 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_29 2100 1902) (Block.part data20_30 0 2058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 2100 1902 (by decide +kernel)) (Block.ok.part holds20_30 0 2058 (by decide +kernel)))
