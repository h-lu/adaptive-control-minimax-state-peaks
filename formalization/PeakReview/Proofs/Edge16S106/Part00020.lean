module

public import PeakReview.Proofs.Edge16S106.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,791 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_66 : Block.ok 16 data24_66 :=
  Block.pass (b := (Block.add (Block.part data25_80 2325 1698) (Block.part data25_81 0 3112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_80 2325 1698 (by decide +kernel)) (Block.ok.part holds25_81 0 3112 (by decide +kernel)))

theorem holds24_65 : Block.ok 16 data24_65 :=
  Block.pass (b := (Block.add (Block.part data25_79 1423 2601) (Block.part data25_80 0 2325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_79 1423 2601 (by decide +kernel)) (Block.ok.part holds25_80 0 2325 (by decide +kernel)))

theorem holds24_64 : Block.ok 16 data24_64 :=
  Block.pass (b := (Block.add (Block.part data25_78 416 3608) (Block.part data25_79 0 1423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_78 416 3608 (by decide +kernel)) (Block.ok.part holds25_79 0 1423 (by decide +kernel)))

theorem holds24_63 : Block.ok 16 data24_63 :=
  Block.pass (b := (Block.add (Block.part data25_76 3303 721) (Block.add data25_77 (Block.part data25_78 0 416)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_76 3303 721 (by decide +kernel)) (Block.ok.add holds25_77 (Block.ok.part holds25_78 0 416 (by decide +kernel))))

theorem holds24_62 : Block.ok 16 data24_62 :=
  Block.pass (b := (Block.add (Block.part data25_75 2584 1439) (Block.part data25_76 0 3303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_75 2584 1439 (by decide +kernel)) (Block.ok.part holds25_76 0 3303 (by decide +kernel)))

theorem holds24_61 : Block.ok 16 data24_61 :=
  Block.pass (b := (Block.add (Block.part data25_74 1878 2146) (Block.part data25_75 0 2584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_74 1878 2146 (by decide +kernel)) (Block.ok.part holds25_75 0 2584 (by decide +kernel)))

theorem holds24_60 : Block.ok 16 data24_60 :=
  Block.pass (b := (Block.add (Block.part data25_73 936 3088) (Block.part data25_74 0 1878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_73 936 3088 (by decide +kernel)) (Block.ok.part holds25_74 0 1878 (by decide +kernel)))

theorem holds24_59 : Block.ok 16 data24_59 :=
  Block.pass (b := (Block.add (Block.part data25_71 3867 157) (Block.add data25_72 (Block.part data25_73 0 936)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_71 3867 157 (by decide +kernel)) (Block.ok.add holds25_72 (Block.ok.part holds25_73 0 936 (by decide +kernel))))

theorem holds24_58 : Block.ok 16 data24_58 :=
  Block.pass (b := (Block.add (Block.part data25_70 2591 1432) (Block.part data25_71 0 3867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_70 2591 1432 (by decide +kernel)) (Block.ok.part holds25_71 0 3867 (by decide +kernel)))

theorem holds24_57 : Block.ok 16 data24_57 :=
  Block.pass (b := (Block.add (Block.part data25_69 1371 2653) (Block.part data25_70 0 2591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_69 1371 2653 (by decide +kernel)) (Block.ok.part holds25_70 0 2591 (by decide +kernel)))

theorem holds24_56 : Block.ok 16 data24_56 :=
  Block.pass (b := (Block.add (Block.part data25_68 212 3812) (Block.part data25_69 0 1371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_68 212 3812 (by decide +kernel)) (Block.ok.part holds25_69 0 1371 (by decide +kernel)))

theorem holds24_55 : Block.ok 16 data24_55 :=
  Block.pass (b := (Block.add (Block.part data25_66 2995 1029) (Block.add data25_67 (Block.part data25_68 0 212)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_66 2995 1029 (by decide +kernel)) (Block.ok.add holds25_67 (Block.ok.part holds25_68 0 212 (by decide +kernel))))

theorem holds24_54 : Block.ok 16 data24_54 :=
  Block.pass (b := (Block.add (Block.part data25_65 1916 2108) (Block.part data25_66 0 2995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_65 1916 2108 (by decide +kernel)) (Block.ok.part holds25_66 0 2995 (by decide +kernel)))

theorem holds24_53 : Block.ok 16 data24_53 :=
  Block.pass (b := (Block.add (Block.part data25_64 833 3190) (Block.part data25_65 0 1916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_64 833 3190 (by decide +kernel)) (Block.ok.part holds25_65 0 1916 (by decide +kernel)))

theorem holds24_52 : Block.ok 16 data24_52 :=
  Block.pass (b := (Block.add (Block.part data25_62 3655 368) (Block.add data25_63 (Block.part data25_64 0 833)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_62 3655 368 (by decide +kernel)) (Block.ok.add holds25_63 (Block.ok.part holds25_64 0 833 (by decide +kernel))))

theorem holds24_51 : Block.ok 16 data24_51 :=
  Block.pass (b := (Block.add (Block.part data25_61 2329 1695) (Block.part data25_62 0 3655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_61 2329 1695 (by decide +kernel)) (Block.ok.part holds25_62 0 3655 (by decide +kernel)))

theorem holds24_50 : Block.ok 16 data24_50 :=
  Block.pass (b := (Block.add (Block.part data25_60 1086 2938) (Block.part data25_61 0 2329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_60 1086 2938 (by decide +kernel)) (Block.ok.part holds25_61 0 2329 (by decide +kernel)))

theorem holds24_49 : Block.ok 16 data24_49 :=
  Block.pass (b := (Block.add (Block.part data25_58 3912 112) (Block.add data25_59 (Block.part data25_60 0 1086)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_58 3912 112 (by decide +kernel)) (Block.ok.add holds25_59 (Block.ok.part holds25_60 0 1086 (by decide +kernel))))

theorem holds24_48 : Block.ok 16 data24_48 :=
  Block.pass (b := (Block.add (Block.part data25_57 2779 1244) (Block.part data25_58 0 3912))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_57 2779 1244 (by decide +kernel)) (Block.ok.part holds25_58 0 3912 (by decide +kernel)))

theorem holds24_47 : Block.ok 16 data24_47 :=
  Block.pass (b := (Block.add (Block.part data25_56 1623 2401) (Block.part data25_57 0 2779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_56 1623 2401 (by decide +kernel)) (Block.ok.part holds25_57 0 2779 (by decide +kernel)))

theorem holds24_46 : Block.ok 16 data24_46 :=
  Block.pass (b := (Block.add (Block.part data25_55 489 3535) (Block.part data25_56 0 1623))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_55 489 3535 (by decide +kernel)) (Block.ok.part holds25_56 0 1623 (by decide +kernel)))

theorem holds24_45 : Block.ok 16 data24_45 :=
  Block.pass (b := (Block.add (Block.part data25_53 3486 538) (Block.add data25_54 (Block.part data25_55 0 489)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_53 3486 538 (by decide +kernel)) (Block.ok.add holds25_54 (Block.ok.part holds25_55 0 489 (by decide +kernel))))

theorem holds24_44 : Block.ok 16 data24_44 :=
  Block.pass (b := (Block.add (Block.part data25_52 2536 1488) (Block.part data25_53 0 3486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_52 2536 1488 (by decide +kernel)) (Block.ok.part holds25_53 0 3486 (by decide +kernel)))

theorem holds24_43 : Block.ok 16 data24_43 :=
  Block.pass (b := (Block.add (Block.part data25_51 1596 2427) (Block.part data25_52 0 2536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_51 1596 2427 (by decide +kernel)) (Block.ok.part holds25_52 0 2536 (by decide +kernel)))

theorem holds24_42 : Block.ok 16 data24_42 :=
  Block.pass (b := (Block.add (Block.part data25_50 570 3454) (Block.part data25_51 0 1596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_50 570 3454 (by decide +kernel)) (Block.ok.part holds25_51 0 1596 (by decide +kernel)))

theorem holds24_41 : Block.ok 16 data24_41 :=
  Block.pass (b := (Block.add (Block.part data25_48 3529 495) (Block.add data25_49 (Block.part data25_50 0 570)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_48 3529 495 (by decide +kernel)) (Block.ok.add holds25_49 (Block.ok.part holds25_50 0 570 (by decide +kernel))))

theorem holds24_40 : Block.ok 16 data24_40 :=
  Block.pass (b := (Block.add (Block.part data25_47 2442 1582) (Block.part data25_48 0 3529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_47 2442 1582 (by decide +kernel)) (Block.ok.part holds25_48 0 3529 (by decide +kernel)))

theorem holds24_39 : Block.ok 16 data24_39 :=
  Block.pass (b := (Block.add (Block.part data25_46 1351 2672) (Block.part data25_47 0 2442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_46 1351 2672 (by decide +kernel)) (Block.ok.part holds25_47 0 2442 (by decide +kernel)))

theorem holds24_38 : Block.ok 16 data24_38 :=
  Block.pass (b := (Block.add (Block.part data25_45 122 3902) (Block.part data25_46 0 1351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_45 122 3902 (by decide +kernel)) (Block.ok.part holds25_46 0 1351 (by decide +kernel)))

theorem holds24_37 : Block.ok 16 data24_37 :=
  Block.pass (b := (Block.add (Block.part data25_43 2878 1146) (Block.add data25_44 (Block.part data25_45 0 122)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_43 2878 1146 (by decide +kernel)) (Block.ok.add holds25_44 (Block.ok.part holds25_45 0 122 (by decide +kernel))))

theorem holds24_36 : Block.ok 16 data24_36 :=
  Block.pass (b := (Block.add (Block.part data25_42 1751 2273) (Block.part data25_43 0 2878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_42 1751 2273 (by decide +kernel)) (Block.ok.part holds25_43 0 2878 (by decide +kernel)))

theorem holds24_35 : Block.ok 16 data24_35 :=
  Block.pass (b := (Block.add (Block.part data25_41 626 3397) (Block.part data25_42 0 1751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_41 626 3397 (by decide +kernel)) (Block.ok.part holds25_42 0 1751 (by decide +kernel)))

theorem holds24_34 : Block.ok 16 data24_34 :=
  Block.pass (b := (Block.add (Block.part data25_39 3518 506) (Block.add data25_40 (Block.part data25_41 0 626)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_39 3518 506 (by decide +kernel)) (Block.ok.add holds25_40 (Block.ok.part holds25_41 0 626 (by decide +kernel))))

theorem holds24_33 : Block.ok 16 data24_33 :=
  Block.pass (b := (Block.add (Block.part data25_38 2474 1549) (Block.part data25_39 0 3518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_38 2474 1549 (by decide +kernel)) (Block.ok.part holds25_39 0 3518 (by decide +kernel)))

theorem holds24_32 : Block.ok 16 data24_32 :=
  Block.pass (b := (Block.add (Block.part data25_37 1284 2740) (Block.part data25_38 0 2474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_37 1284 2740 (by decide +kernel)) (Block.ok.part holds25_38 0 2474 (by decide +kernel)))

theorem holds24_31 : Block.ok 16 data24_31 :=
  Block.pass (b := (Block.add (Block.part data25_36 273 3750) (Block.part data25_37 0 1284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_36 273 3750 (by decide +kernel)) (Block.ok.part holds25_37 0 1284 (by decide +kernel)))

theorem holds24_30 : Block.ok 16 data24_30 :=
  Block.pass (b := (Block.add (Block.part data25_34 3406 618) (Block.add data25_35 (Block.part data25_36 0 273)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_34 3406 618 (by decide +kernel)) (Block.ok.add holds25_35 (Block.ok.part holds25_36 0 273 (by decide +kernel))))

theorem holds24_29 : Block.ok 16 data24_29 :=
  Block.pass (b := (Block.add (Block.part data25_33 2588 1435) (Block.part data25_34 0 3406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_33 2588 1435 (by decide +kernel)) (Block.ok.part holds25_34 0 3406 (by decide +kernel)))

theorem holds24_28 : Block.ok 16 data24_28 :=
  Block.pass (b := (Block.add (Block.part data25_32 1741 2283) (Block.part data25_33 0 2588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_32 1741 2283 (by decide +kernel)) (Block.ok.part holds25_33 0 2588 (by decide +kernel)))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part data25_31 863 3160) (Block.part data25_32 0 1741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_31 863 3160 (by decide +kernel)) (Block.ok.part holds25_32 0 1741 (by decide +kernel)))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part data25_29 3940 84) (Block.add data25_30 (Block.part data25_31 0 863)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_29 3940 84 (by decide +kernel)) (Block.ok.add holds25_30 (Block.ok.part holds25_31 0 863 (by decide +kernel))))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part data25_28 2875 1148) (Block.part data25_29 0 3940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_28 2875 1148 (by decide +kernel)) (Block.ok.part holds25_29 0 3940 (by decide +kernel)))
