module

public import PeakReview.Proofs.Edge16S078.Part00055

/-! Terminal root 16. The kernel checks every transition on 166,762 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_24 2436 1550) (Block.part data18_25 0 3644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 2436 1550 (by decide +kernel)) (Block.ok.part holds18_25 0 3644 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_23 1242 2744) (Block.part data18_24 0 2436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 1242 2744 (by decide +kernel)) (Block.ok.part holds18_24 0 2436 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_22 28 3959) (Block.part data18_23 0 1242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 28 3959 (by decide +kernel)) (Block.ok.part holds18_23 0 1242 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_20 2717 1270) (Block.add data18_21 (Block.part data18_22 0 28)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 2717 1270 (by decide +kernel)) (Block.ok.add holds18_21 (Block.ok.part holds18_22 0 28 (by decide +kernel))))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_19 1483 2503) (Block.part data18_20 0 2717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 1483 2503 (by decide +kernel)) (Block.ok.part holds18_20 0 2717 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_18 332 3654) (Block.part data18_19 0 1483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 332 3654 (by decide +kernel)) (Block.ok.part holds18_19 0 1483 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_16 3102 884) (Block.add data18_17 (Block.part data18_18 0 332)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 3102 884 (by decide +kernel)) (Block.ok.add holds18_17 (Block.ok.part holds18_18 0 332 (by decide +kernel))))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_15 1835 2152) (Block.part data18_16 0 3102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 1835 2152 (by decide +kernel)) (Block.ok.part holds18_16 0 3102 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_14 506 3480) (Block.part data18_15 0 1835))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 506 3480 (by decide +kernel)) (Block.ok.part holds18_15 0 1835 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 3307 680) (Block.add data18_13 (Block.part data18_14 0 506)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 3307 680 (by decide +kernel)) (Block.ok.add holds18_13 (Block.ok.part holds18_14 0 506 (by decide +kernel))))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 2184 1802) (Block.part data18_12 0 3307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 2184 1802 (by decide +kernel)) (Block.ok.part holds18_12 0 3307 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_10 1112 2875) (Block.part data18_11 0 2184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 1112 2875 (by decide +kernel)) (Block.ok.part holds18_11 0 2184 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_9 22 3964) (Block.part data18_10 0 1112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 22 3964 (by decide +kernel)) (Block.ok.part holds18_10 0 1112 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 2813 1174) (Block.add data18_8 (Block.part data18_9 0 22)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2813 1174 (by decide +kernel)) (Block.ok.add holds18_8 (Block.ok.part holds18_9 0 22 (by decide +kernel))))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 1625 2361) (Block.part data18_7 0 2813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1625 2361 (by decide +kernel)) (Block.ok.part holds18_7 0 2813 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 536 3451) (Block.part data18_6 0 1625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 536 3451 (by decide +kernel)) (Block.ok.part holds18_6 0 1625 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 3385 601) (Block.add data18_4 (Block.part data18_5 0 536)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3385 601 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 536 (by decide +kernel))))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2369 1618) (Block.part data18_3 0 3385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2369 1618 (by decide +kernel)) (Block.ok.part holds18_3 0 3385 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1192 2794) (Block.part data18_2 0 2369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1192 2794 (by decide +kernel)) (Block.ok.part holds18_2 0 2369 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1192 (by decide +kernel)))

theorem holds16_51 : Block.ok 16 data16_51 :=
  Block.pass (b := (Block.add (Block.part data17_65 2458 1526) data17_66)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_65 2458 1526 (by decide +kernel)) holds17_66)

theorem holds16_50 : Block.ok 16 data16_50 :=
  Block.pass (b := (Block.add (Block.part data17_64 1038 2945) (Block.part data17_65 0 2458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_64 1038 2945 (by decide +kernel)) (Block.ok.part holds17_65 0 2458 (by decide +kernel)))

theorem holds16_49 : Block.ok 16 data16_49 :=
  Block.pass (b := (Block.add (Block.part data17_62 3631 352) (Block.add data17_63 (Block.part data17_64 0 1038)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_62 3631 352 (by decide +kernel)) (Block.ok.add holds17_63 (Block.ok.part holds17_64 0 1038 (by decide +kernel))))

theorem holds16_48 : Block.ok 16 data16_48 :=
  Block.pass (b := (Block.add (Block.part data17_61 2189 1795) (Block.part data17_62 0 3631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_61 2189 1795 (by decide +kernel)) (Block.ok.part holds17_62 0 3631 (by decide +kernel)))

theorem holds16_47 : Block.ok 16 data16_47 :=
  Block.pass (b := (Block.add (Block.part data17_60 680 3304) (Block.part data17_61 0 2189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_60 680 3304 (by decide +kernel)) (Block.ok.part holds17_61 0 2189 (by decide +kernel)))

theorem holds16_46 : Block.ok 16 data16_46 :=
  Block.pass (b := (Block.add (Block.part data17_58 3227 757) (Block.add data17_59 (Block.part data17_60 0 680)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_58 3227 757 (by decide +kernel)) (Block.ok.add holds17_59 (Block.ok.part holds17_60 0 680 (by decide +kernel))))

theorem holds16_45 : Block.ok 16 data16_45 :=
  Block.pass (b := (Block.add (Block.part data17_57 1825 2158) (Block.part data17_58 0 3227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_57 1825 2158 (by decide +kernel)) (Block.ok.part holds17_58 0 3227 (by decide +kernel)))

theorem holds16_44 : Block.ok 16 data16_44 :=
  Block.pass (b := (Block.add (Block.part data17_56 286 3698) (Block.part data17_57 0 1825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_56 286 3698 (by decide +kernel)) (Block.ok.part holds17_57 0 1825 (by decide +kernel)))

theorem holds16_43 : Block.ok 16 data16_43 :=
  Block.pass (b := (Block.add (Block.part data17_54 2939 1045) (Block.add data17_55 (Block.part data17_56 0 286)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_54 2939 1045 (by decide +kernel)) (Block.ok.add holds17_55 (Block.ok.part holds17_56 0 286 (by decide +kernel))))

theorem holds16_42 : Block.ok 16 data16_42 :=
  Block.pass (b := (Block.add (Block.part data17_53 1588 2396) (Block.part data17_54 0 2939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_53 1588 2396 (by decide +kernel)) (Block.ok.part holds17_54 0 2939 (by decide +kernel)))

theorem holds16_41 : Block.ok 16 data16_41 :=
  Block.pass (b := (Block.add (Block.part data17_52 311 3672) (Block.part data17_53 0 1588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_52 311 3672 (by decide +kernel)) (Block.ok.part holds17_53 0 1588 (by decide +kernel)))

theorem holds16_40 : Block.ok 16 data16_40 :=
  Block.pass (b := (Block.add (Block.part data17_50 3070 913) (Block.add data17_51 (Block.part data17_52 0 311)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_50 3070 913 (by decide +kernel)) (Block.ok.add holds17_51 (Block.ok.part holds17_52 0 311 (by decide +kernel))))

theorem holds16_39 : Block.ok 16 data16_39 :=
  Block.pass (b := (Block.add (Block.part data17_49 1787 2197) (Block.part data17_50 0 3070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_49 1787 2197 (by decide +kernel)) (Block.ok.part holds17_50 0 3070 (by decide +kernel)))

theorem holds16_38 : Block.ok 16 data16_38 :=
  Block.pass (b := (Block.add (Block.part data17_48 412 3572) (Block.part data17_49 0 1787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_48 412 3572 (by decide +kernel)) (Block.ok.part holds17_49 0 1787 (by decide +kernel)))

theorem holds16_37 : Block.ok 16 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_46 3118 866) (Block.add data17_47 (Block.part data17_48 0 412)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_46 3118 866 (by decide +kernel)) (Block.ok.add holds17_47 (Block.ok.part holds17_48 0 412 (by decide +kernel))))

theorem holds16_36 : Block.ok 16 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_45 1763 2220) (Block.part data17_46 0 3118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_45 1763 2220 (by decide +kernel)) (Block.ok.part holds17_46 0 3118 (by decide +kernel)))

theorem holds16_35 : Block.ok 16 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_44 498 3486) (Block.part data17_45 0 1763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_44 498 3486 (by decide +kernel)) (Block.ok.part holds17_45 0 1763 (by decide +kernel)))

theorem holds16_34 : Block.ok 16 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_42 3237 747) (Block.add data17_43 (Block.part data17_44 0 498)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_42 3237 747 (by decide +kernel)) (Block.ok.add holds17_43 (Block.ok.part holds17_44 0 498 (by decide +kernel))))

theorem holds16_33 : Block.ok 16 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_41 2043 1941) (Block.part data17_42 0 3237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_41 2043 1941 (by decide +kernel)) (Block.ok.part holds17_42 0 3237 (by decide +kernel)))

theorem holds16_32 : Block.ok 16 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_40 800 3183) (Block.part data17_41 0 2043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_40 800 3183 (by decide +kernel)) (Block.ok.part holds17_41 0 2043 (by decide +kernel)))

theorem holds16_31 : Block.ok 16 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_38 3587 396) (Block.add data17_39 (Block.part data17_40 0 800)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 3587 396 (by decide +kernel)) (Block.ok.add holds17_39 (Block.ok.part holds17_40 0 800 (by decide +kernel))))

theorem holds16_30 : Block.ok 16 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_37 2549 1435) (Block.part data17_38 0 3587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 2549 1435 (by decide +kernel)) (Block.ok.part holds17_38 0 3587 (by decide +kernel)))
