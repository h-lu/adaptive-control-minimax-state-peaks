module

public import PeakReview.Proofs.Press22.Part00098

/-! Terminal root 22. The kernel checks every transition on 146,306 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds28_46 : Block.ok 22 data28_46 :=
  Block.pass (b := (Block.add (Block.part data29_48 1553 2499) (Block.part data29_49 0 1696))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_48 1553 2499 (by decide +kernel)) (Block.ok.part holds29_49 0 1696 (by decide +kernel)))

theorem holds28_45 : Block.ok 22 data28_45 :=
  Block.pass (b := (Block.add (Block.part data29_47 1309 2744) (Block.part data29_48 0 1553))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_47 1309 2744 (by decide +kernel)) (Block.ok.part holds29_48 0 1553 (by decide +kernel)))

theorem holds28_44 : Block.ok 22 data28_44 :=
  Block.pass (b := (Block.add (Block.part data29_46 1014 3039) (Block.part data29_47 0 1309))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_46 1014 3039 (by decide +kernel)) (Block.ok.part holds29_47 0 1309 (by decide +kernel)))

theorem holds28_43 : Block.ok 22 data28_43 :=
  Block.pass (b := (Block.add (Block.part data29_45 1067 2985) (Block.part data29_46 0 1014))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_45 1067 2985 (by decide +kernel)) (Block.ok.part holds29_46 0 1014 (by decide +kernel)))

theorem holds28_42 : Block.ok 22 data28_42 :=
  Block.pass (b := (Block.add (Block.part data29_44 1084 2969) (Block.part data29_45 0 1067))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_44 1084 2969 (by decide +kernel)) (Block.ok.part holds29_45 0 1067 (by decide +kernel)))

theorem holds28_41 : Block.ok 22 data28_41 :=
  Block.pass (b := (Block.add (Block.part data29_43 981 3071) (Block.part data29_44 0 1084))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_43 981 3071 (by decide +kernel)) (Block.ok.part holds29_44 0 1084 (by decide +kernel)))

theorem holds28_40 : Block.ok 22 data28_40 :=
  Block.pass (b := (Block.add (Block.part data29_42 802 3251) (Block.part data29_43 0 981))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_42 802 3251 (by decide +kernel)) (Block.ok.part holds29_43 0 981 (by decide +kernel)))

theorem holds28_39 : Block.ok 22 data28_39 :=
  Block.pass (b := (Block.add (Block.part data29_41 644 3408) (Block.part data29_42 0 802))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_41 644 3408 (by decide +kernel)) (Block.ok.part holds29_42 0 802 (by decide +kernel)))

theorem holds28_38 : Block.ok 22 data28_38 :=
  Block.pass (b := (Block.add (Block.part data29_40 446 3607) (Block.part data29_41 0 644))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_40 446 3607 (by decide +kernel)) (Block.ok.part holds29_41 0 644 (by decide +kernel)))

theorem holds28_37 : Block.ok 22 data28_37 :=
  Block.pass (b := (Block.add (Block.part data29_39 273 3779) (Block.part data29_40 0 446))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_39 273 3779 (by decide +kernel)) (Block.ok.part holds29_40 0 446 (by decide +kernel)))

theorem holds28_36 : Block.ok 22 data28_36 :=
  Block.pass (b := (Block.add (Block.part data29_38 71 3982) (Block.part data29_39 0 273))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_38 71 3982 (by decide +kernel)) (Block.ok.part holds29_39 0 273 (by decide +kernel)))

theorem holds28_35 : Block.ok 22 data28_35 :=
  Block.pass (b := (Block.add (Block.part data29_36 3868 185) (Block.add data29_37 (Block.part data29_38 0 71)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_36 3868 185 (by decide +kernel)) (Block.ok.add holds29_37 (Block.ok.part holds29_38 0 71 (by decide +kernel))))

theorem holds28_34 : Block.ok 22 data28_34 :=
  Block.pass (b := (Block.add (Block.part data29_35 3681 371) (Block.part data29_36 0 3868))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_35 3681 371 (by decide +kernel)) (Block.ok.part holds29_36 0 3868 (by decide +kernel)))

theorem holds28_33 : Block.ok 22 data28_33 :=
  Block.pass (b := (Block.add (Block.part data29_34 3498 555) (Block.part data29_35 0 3681))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_34 3498 555 (by decide +kernel)) (Block.ok.part holds29_35 0 3681 (by decide +kernel)))

theorem holds28_32 : Block.ok 22 data28_32 :=
  Block.pass (b := (Block.add (Block.part data29_33 3332 721) (Block.part data29_34 0 3498))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_33 3332 721 (by decide +kernel)) (Block.ok.part holds29_34 0 3498 (by decide +kernel)))

theorem holds28_31 : Block.ok 22 data28_31 :=
  Block.pass (b := (Block.add (Block.part data29_32 3155 897) (Block.part data29_33 0 3332))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_32 3155 897 (by decide +kernel)) (Block.ok.part holds29_33 0 3332 (by decide +kernel)))

theorem holds28_30 : Block.ok 22 data28_30 :=
  Block.pass (b := (Block.add (Block.part data29_31 2941 1112) (Block.part data29_32 0 3155))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_31 2941 1112 (by decide +kernel)) (Block.ok.part holds29_32 0 3155 (by decide +kernel)))

theorem holds28_29 : Block.ok 22 data28_29 :=
  Block.pass (b := (Block.add (Block.part data29_30 2714 1338) (Block.part data29_31 0 2941))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_30 2714 1338 (by decide +kernel)) (Block.ok.part holds29_31 0 2941 (by decide +kernel)))

theorem holds28_28 : Block.ok 22 data28_28 :=
  Block.pass (b := (Block.add (Block.part data29_29 2413 1640) (Block.part data29_30 0 2714))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_29 2413 1640 (by decide +kernel)) (Block.ok.part holds29_30 0 2714 (by decide +kernel)))

theorem holds28_27 : Block.ok 22 data28_27 :=
  Block.pass (b := (Block.add (Block.part data29_28 2318 1734) (Block.part data29_29 0 2413))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_28 2318 1734 (by decide +kernel)) (Block.ok.part holds29_29 0 2413 (by decide +kernel)))

theorem holds28_26 : Block.ok 22 data28_26 :=
  Block.pass (b := (Block.add (Block.part data29_27 2195 1858) (Block.part data29_28 0 2318))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_27 2195 1858 (by decide +kernel)) (Block.ok.part holds29_28 0 2318 (by decide +kernel)))

theorem holds28_25 : Block.ok 22 data28_25 :=
  Block.pass (b := (Block.add (Block.part data29_26 2021 2031) (Block.part data29_27 0 2195))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_26 2021 2031 (by decide +kernel)) (Block.ok.part holds29_27 0 2195 (by decide +kernel)))

theorem holds28_24 : Block.ok 22 data28_24 :=
  Block.pass (b := (Block.add (Block.part data29_25 1813 2240) (Block.part data29_26 0 2021))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_25 1813 2240 (by decide +kernel)) (Block.ok.part holds29_26 0 2021 (by decide +kernel)))

theorem holds28_23 : Block.ok 22 data28_23 :=
  Block.pass (b := (Block.add (Block.part data29_24 1547 2505) (Block.part data29_25 0 1813))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_24 1547 2505 (by decide +kernel)) (Block.ok.part holds29_25 0 1813 (by decide +kernel)))

theorem holds28_22 : Block.ok 22 data28_22 :=
  Block.pass (b := (Block.add (Block.part data29_23 1133 2920) (Block.part data29_24 0 1547))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_23 1133 2920 (by decide +kernel)) (Block.ok.part holds29_24 0 1547 (by decide +kernel)))

theorem holds28_21 : Block.ok 22 data28_21 :=
  Block.pass (b := (Block.add (Block.part data29_22 746 3307) (Block.part data29_23 0 1133))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_22 746 3307 (by decide +kernel)) (Block.ok.part holds29_23 0 1133 (by decide +kernel)))

theorem holds28_20 : Block.ok 22 data28_20 :=
  Block.pass (b := (Block.add (Block.part data29_21 361 3691) (Block.part data29_22 0 746))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_21 361 3691 (by decide +kernel)) (Block.ok.part holds29_22 0 746 (by decide +kernel)))

theorem holds28_19 : Block.ok 22 data28_19 :=
  Block.pass (b := (Block.add (Block.part data29_20 12 4041) (Block.part data29_21 0 361))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_20 12 4041 (by decide +kernel)) (Block.ok.part holds29_21 0 361 (by decide +kernel)))

theorem holds28_18 : Block.ok 22 data28_18 :=
  Block.pass (b := (Block.add (Block.part data29_18 3639 414) (Block.add data29_19 (Block.part data29_20 0 12)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_18 3639 414 (by decide +kernel)) (Block.ok.add holds29_19 (Block.ok.part holds29_20 0 12 (by decide +kernel))))

theorem holds28_17 : Block.ok 22 data28_17 :=
  Block.pass (b := (Block.add (Block.part data29_17 3174 878) (Block.part data29_18 0 3639))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_17 3174 878 (by decide +kernel)) (Block.ok.part holds29_18 0 3639 (by decide +kernel)))

theorem holds28_16 : Block.ok 22 data28_16 :=
  Block.pass (b := (Block.add (Block.part data29_16 2830 1223) (Block.part data29_17 0 3174))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_16 2830 1223 (by decide +kernel)) (Block.ok.part holds29_17 0 3174 (by decide +kernel)))

theorem holds28_15 : Block.ok 22 data28_15 :=
  Block.pass (b := (Block.add (Block.part data29_15 2554 1498) (Block.part data29_16 0 2830))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_15 2554 1498 (by decide +kernel)) (Block.ok.part holds29_16 0 2830 (by decide +kernel)))

theorem holds28_14 : Block.ok 22 data28_14 :=
  Block.pass (b := (Block.add (Block.part data29_14 2106 1947) (Block.part data29_15 0 2554))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_14 2106 1947 (by decide +kernel)) (Block.ok.part holds29_15 0 2554 (by decide +kernel)))

theorem holds28_13 : Block.ok 22 data28_13 :=
  Block.pass (b := (Block.add (Block.part data29_13 1765 2287) (Block.part data29_14 0 2106))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_13 1765 2287 (by decide +kernel)) (Block.ok.part holds29_14 0 2106 (by decide +kernel)))

theorem holds28_12 : Block.ok 22 data28_12 :=
  Block.pass (b := (Block.add (Block.part data29_12 1328 2725) (Block.part data29_13 0 1765))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_12 1328 2725 (by decide +kernel)) (Block.ok.part holds29_13 0 1765 (by decide +kernel)))

theorem holds28_11 : Block.ok 22 data28_11 :=
  Block.pass (b := (Block.add (Block.part data29_11 977 3076) (Block.part data29_12 0 1328))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_11 977 3076 (by decide +kernel)) (Block.ok.part holds29_12 0 1328 (by decide +kernel)))
