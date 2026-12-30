module

public import PeakReview.Proofs.Edge16S031.Part00055

/-! Terminal root 16. The kernel checks every transition on 166,412 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 1528 2480) (Block.part data20_6 0 1929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1528 2480 (by decide +kernel)) (Block.ok.part holds20_6 0 1929 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 1223 2786) (Block.part data20_5 0 1528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1223 2786 (by decide +kernel)) (Block.ok.part holds20_5 0 1528 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 998 3011) (Block.part data20_4 0 1223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 998 3011 (by decide +kernel)) (Block.ok.part holds20_4 0 1223 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 705 3303) (Block.part data20_3 0 998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 705 3303 (by decide +kernel)) (Block.ok.part holds20_3 0 998 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 351 3658) (Block.part data20_2 0 705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 351 3658 (by decide +kernel)) (Block.ok.part holds20_2 0 705 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 351 (by decide +kernel)))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_50 3598 395) data19_51)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 3598 395 (by decide +kernel)) holds19_51)

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_49 3065 927) (Block.part data19_50 0 3598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 3065 927 (by decide +kernel)) (Block.ok.part holds19_50 0 3598 (by decide +kernel)))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_48 2392 1601) (Block.part data19_49 0 3065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 2392 1601 (by decide +kernel)) (Block.ok.part holds19_49 0 3065 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_47 1615 2377) (Block.part data19_48 0 2392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 1615 2377 (by decide +kernel)) (Block.ok.part holds19_48 0 2392 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_46 862 3131) (Block.part data19_47 0 1615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 862 3131 (by decide +kernel)) (Block.ok.part holds19_47 0 1615 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_45 96 3897) (Block.part data19_46 0 862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 96 3897 (by decide +kernel)) (Block.ok.part holds19_46 0 862 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_43 3223 770) (Block.add data19_44 (Block.part data19_45 0 96)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 3223 770 (by decide +kernel)) (Block.ok.add holds19_44 (Block.ok.part holds19_45 0 96 (by decide +kernel))))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_42 2377 1615) (Block.part data19_43 0 3223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 2377 1615 (by decide +kernel)) (Block.ok.part holds19_43 0 3223 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_41 1502 2491) (Block.part data19_42 0 2377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 1502 2491 (by decide +kernel)) (Block.ok.part holds19_42 0 2377 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_40 454 3538) (Block.part data19_41 0 1502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 454 3538 (by decide +kernel)) (Block.ok.part holds19_41 0 1502 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_38 3555 438) (Block.add data19_39 (Block.part data19_40 0 454)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 3555 438 (by decide +kernel)) (Block.ok.add holds19_39 (Block.ok.part holds19_40 0 454 (by decide +kernel))))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_37 2927 1065) (Block.part data19_38 0 3555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 2927 1065 (by decide +kernel)) (Block.ok.part holds19_38 0 3555 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_36 2259 1734) (Block.part data19_37 0 2927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 2259 1734 (by decide +kernel)) (Block.ok.part holds19_37 0 2927 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_35 1551 2441) (Block.part data19_36 0 2259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 1551 2441 (by decide +kernel)) (Block.ok.part holds19_36 0 2259 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_34 812 3181) (Block.part data19_35 0 1551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 812 3181 (by decide +kernel)) (Block.ok.part holds19_35 0 1551 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_33 147 3845) (Block.part data19_34 0 812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 147 3845 (by decide +kernel)) (Block.ok.part holds19_34 0 812 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_31 3723 270) (Block.add data19_32 (Block.part data19_33 0 147)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 3723 270 (by decide +kernel)) (Block.ok.add holds19_32 (Block.ok.part holds19_33 0 147 (by decide +kernel))))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_30 3241 751) (Block.part data19_31 0 3723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 3241 751 (by decide +kernel)) (Block.ok.part holds19_31 0 3723 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_29 2598 1395) (Block.part data19_30 0 3241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 2598 1395 (by decide +kernel)) (Block.ok.part holds19_30 0 3241 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_28 1834 2158) (Block.part data19_29 0 2598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 1834 2158 (by decide +kernel)) (Block.ok.part holds19_29 0 2598 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_27 1174 2819) (Block.part data19_28 0 1834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 1174 2819 (by decide +kernel)) (Block.ok.part holds19_28 0 1834 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_26 418 3574) (Block.part data19_27 0 1174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 418 3574 (by decide +kernel)) (Block.ok.part holds19_27 0 1174 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_24 3788 205) (Block.add data19_25 (Block.part data19_26 0 418)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 3788 205 (by decide +kernel)) (Block.ok.add holds19_25 (Block.ok.part holds19_26 0 418 (by decide +kernel))))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_23 3119 873) (Block.part data19_24 0 3788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 3119 873 (by decide +kernel)) (Block.ok.part holds19_24 0 3788 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_22 2459 1534) (Block.part data19_23 0 3119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 2459 1534 (by decide +kernel)) (Block.ok.part holds19_23 0 3119 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_21 1997 1995) (Block.part data19_22 0 2459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 1997 1995 (by decide +kernel)) (Block.ok.part holds19_22 0 2459 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_20 1703 2290) (Block.part data19_21 0 1997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 1703 2290 (by decide +kernel)) (Block.ok.part holds19_21 0 1997 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_19 1248 2745) (Block.part data19_20 0 1703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1248 2745 (by decide +kernel)) (Block.ok.part holds19_20 0 1703 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_18 606 3386) (Block.part data19_19 0 1248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 606 3386 (by decide +kernel)) (Block.ok.part holds19_19 0 1248 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_17 47 3946) (Block.part data19_18 0 606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 47 3946 (by decide +kernel)) (Block.ok.part holds19_18 0 606 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_15 3562 431) (Block.add data19_16 (Block.part data19_17 0 47)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 3562 431 (by decide +kernel)) (Block.ok.add holds19_16 (Block.ok.part holds19_17 0 47 (by decide +kernel))))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_14 2899 1093) (Block.part data19_15 0 3562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2899 1093 (by decide +kernel)) (Block.ok.part holds19_15 0 3562 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_13 2251 1742) (Block.part data19_14 0 2899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 2251 1742 (by decide +kernel)) (Block.ok.part holds19_14 0 2899 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_12 1613 2380) (Block.part data19_13 0 2251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 1613 2380 (by decide +kernel)) (Block.ok.part holds19_13 0 2251 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_11 961 3031) (Block.part data19_12 0 1613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 961 3031 (by decide +kernel)) (Block.ok.part holds19_12 0 1613 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_10 321 3672) (Block.part data19_11 0 961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 321 3672 (by decide +kernel)) (Block.ok.part holds19_11 0 961 (by decide +kernel)))
