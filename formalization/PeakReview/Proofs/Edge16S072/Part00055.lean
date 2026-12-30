module

public import PeakReview.Proofs.Edge16S072.Part00048

/-! Terminal root 16. The kernel checks every transition on 168,877 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_54 : Block.ok 16 data17_54 :=
  Block.pass (b := (Block.add (Block.part data18_69 1361 2632) (Block.part data18_70 0 2687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_69 1361 2632 (by decide +kernel)) (Block.ok.part holds18_70 0 2687 (by decide +kernel)))

theorem holds17_53 : Block.ok 16 data17_53 :=
  Block.pass (b := (Block.add (Block.part data18_67 3941 52) (Block.add data18_68 (Block.part data18_69 0 1361)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_67 3941 52 (by decide +kernel)) (Block.ok.add holds18_68 (Block.ok.part holds18_69 0 1361 (by decide +kernel))))

theorem holds17_52 : Block.ok 16 data17_52 :=
  Block.pass (b := (Block.add (Block.part data18_66 2616 1378) (Block.part data18_67 0 3941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_66 2616 1378 (by decide +kernel)) (Block.ok.part holds18_67 0 3941 (by decide +kernel)))

theorem holds17_51 : Block.ok 16 data17_51 :=
  Block.pass (b := (Block.add (Block.part data18_65 1318 2675) (Block.part data18_66 0 2616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_65 1318 2675 (by decide +kernel)) (Block.ok.part holds18_66 0 2616 (by decide +kernel)))

theorem holds17_50 : Block.ok 16 data17_50 :=
  Block.pass (b := (Block.add (Block.part data18_63 3901 92) (Block.add data18_64 (Block.part data18_65 0 1318)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_63 3901 92 (by decide +kernel)) (Block.ok.add holds18_64 (Block.ok.part holds18_65 0 1318 (by decide +kernel))))

theorem holds17_49 : Block.ok 16 data17_49 :=
  Block.pass (b := (Block.add (Block.part data18_62 2641 1353) (Block.part data18_63 0 3901))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_62 2641 1353 (by decide +kernel)) (Block.ok.part holds18_63 0 3901 (by decide +kernel)))

theorem holds17_48 : Block.ok 16 data17_48 :=
  Block.pass (b := (Block.add (Block.part data18_61 1428 2566) (Block.part data18_62 0 2641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_61 1428 2566 (by decide +kernel)) (Block.ok.part holds18_62 0 2641 (by decide +kernel)))

theorem holds17_47 : Block.ok 16 data17_47 :=
  Block.pass (b := (Block.add (Block.part data18_60 175 3818) (Block.part data18_61 0 1428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_60 175 3818 (by decide +kernel)) (Block.ok.part holds18_61 0 1428 (by decide +kernel)))

theorem holds17_46 : Block.ok 16 data17_46 :=
  Block.pass (b := (Block.add (Block.part data18_58 2863 1130) (Block.add data18_59 (Block.part data18_60 0 175)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_58 2863 1130 (by decide +kernel)) (Block.ok.add holds18_59 (Block.ok.part holds18_60 0 175 (by decide +kernel))))

theorem holds17_45 : Block.ok 16 data17_45 :=
  Block.pass (b := (Block.add (Block.part data18_57 1527 2467) (Block.part data18_58 0 2863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_57 1527 2467 (by decide +kernel)) (Block.ok.part holds18_58 0 2863 (by decide +kernel)))

theorem holds17_44 : Block.ok 16 data17_44 :=
  Block.pass (b := (Block.add (Block.part data18_56 189 3804) (Block.part data18_57 0 1527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_56 189 3804 (by decide +kernel)) (Block.ok.part holds18_57 0 1527 (by decide +kernel)))

theorem holds17_43 : Block.ok 16 data17_43 :=
  Block.pass (b := (Block.add (Block.part data18_54 3050 943) (Block.add data18_55 (Block.part data18_56 0 189)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_54 3050 943 (by decide +kernel)) (Block.ok.add holds18_55 (Block.ok.part holds18_56 0 189 (by decide +kernel))))

theorem holds17_42 : Block.ok 16 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_53 1781 2213) (Block.part data18_54 0 3050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_53 1781 2213 (by decide +kernel)) (Block.ok.part holds18_54 0 3050 (by decide +kernel)))

theorem holds17_41 : Block.ok 16 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_52 639 3354) (Block.part data18_53 0 1781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_52 639 3354 (by decide +kernel)) (Block.ok.part holds18_53 0 1781 (by decide +kernel)))

theorem holds17_40 : Block.ok 16 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_50 3489 504) (Block.add data18_51 (Block.part data18_52 0 639)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_50 3489 504 (by decide +kernel)) (Block.ok.add holds18_51 (Block.ok.part holds18_52 0 639 (by decide +kernel))))

theorem holds17_39 : Block.ok 16 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_49 2316 1678) (Block.part data18_50 0 3489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 2316 1678 (by decide +kernel)) (Block.ok.part holds18_50 0 3489 (by decide +kernel)))

theorem holds17_38 : Block.ok 16 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_48 1159 2834) (Block.part data18_49 0 2316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 1159 2834 (by decide +kernel)) (Block.ok.part holds18_49 0 2316 (by decide +kernel)))

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_47 65 3929) (Block.part data18_48 0 1159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_47 65 3929 (by decide +kernel)) (Block.ok.part holds18_48 0 1159 (by decide +kernel)))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_45 2930 1064) (Block.add data18_46 (Block.part data18_47 0 65)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 2930 1064 (by decide +kernel)) (Block.ok.add holds18_46 (Block.ok.part holds18_47 0 65 (by decide +kernel))))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_44 1767 2226) (Block.part data18_45 0 2930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 1767 2226 (by decide +kernel)) (Block.ok.part holds18_45 0 2930 (by decide +kernel)))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_43 567 3427) (Block.part data18_44 0 1767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 567 3427 (by decide +kernel)) (Block.ok.part holds18_44 0 1767 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_41 3475 519) (Block.add data18_42 (Block.part data18_43 0 567)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 3475 519 (by decide +kernel)) (Block.ok.add holds18_42 (Block.ok.part holds18_43 0 567 (by decide +kernel))))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_40 2324 1670) (Block.part data18_41 0 3475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 2324 1670 (by decide +kernel)) (Block.ok.part holds18_41 0 3475 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_39 1123 2870) (Block.part data18_40 0 2324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 1123 2870 (by decide +kernel)) (Block.ok.part holds18_40 0 2324 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_37 3801 192) (Block.add data18_38 (Block.part data18_39 0 1123)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 3801 192 (by decide +kernel)) (Block.ok.add holds18_38 (Block.ok.part holds18_39 0 1123 (by decide +kernel))))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_36 2581 1413) (Block.part data18_37 0 3801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 2581 1413 (by decide +kernel)) (Block.ok.part holds18_37 0 3801 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_35 1445 2548) (Block.part data18_36 0 2581))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 1445 2548 (by decide +kernel)) (Block.ok.part holds18_36 0 2581 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_34 250 3744) (Block.part data18_35 0 1445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 250 3744 (by decide +kernel)) (Block.ok.part holds18_35 0 1445 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_32 2996 998) (Block.add data18_33 (Block.part data18_34 0 250)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 2996 998 (by decide +kernel)) (Block.ok.add holds18_33 (Block.ok.part holds18_34 0 250 (by decide +kernel))))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_31 1659 2334) (Block.part data18_32 0 2996))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 1659 2334 (by decide +kernel)) (Block.ok.part holds18_32 0 2996 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_30 415 3579) (Block.part data18_31 0 1659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 415 3579 (by decide +kernel)) (Block.ok.part holds18_31 0 1659 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_28 3264 730) (Block.add data18_29 (Block.part data18_30 0 415)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 3264 730 (by decide +kernel)) (Block.ok.add holds18_29 (Block.ok.part holds18_30 0 415 (by decide +kernel))))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_27 2045 1948) (Block.part data18_28 0 3264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 2045 1948 (by decide +kernel)) (Block.ok.part holds18_28 0 3264 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_26 834 3160) (Block.part data18_27 0 2045))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 834 3160 (by decide +kernel)) (Block.ok.part holds18_27 0 2045 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_24 3581 413) (Block.add data18_25 (Block.part data18_26 0 834)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 3581 413 (by decide +kernel)) (Block.ok.add holds18_25 (Block.ok.part holds18_26 0 834 (by decide +kernel))))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_23 2485 1508) (Block.part data18_24 0 3581))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 2485 1508 (by decide +kernel)) (Block.ok.part holds18_24 0 3581 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_22 1546 2448) (Block.part data18_23 0 2485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 1546 2448 (by decide +kernel)) (Block.ok.part holds18_23 0 2485 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_21 538 3455) (Block.part data18_22 0 1546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 538 3455 (by decide +kernel)) (Block.ok.part holds18_22 0 1546 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_19 3494 500) (Block.add data18_20 (Block.part data18_21 0 538)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 3494 500 (by decide +kernel)) (Block.ok.add holds18_20 (Block.ok.part holds18_21 0 538 (by decide +kernel))))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_18 2619 1374) (Block.part data18_19 0 3494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 2619 1374 (by decide +kernel)) (Block.ok.part holds18_19 0 3494 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_17 1766 2228) (Block.part data18_18 0 2619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 1766 2228 (by decide +kernel)) (Block.ok.part holds18_18 0 2619 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_16 806 3187) (Block.part data18_17 0 1766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 806 3187 (by decide +kernel)) (Block.ok.part holds18_17 0 1766 (by decide +kernel)))
