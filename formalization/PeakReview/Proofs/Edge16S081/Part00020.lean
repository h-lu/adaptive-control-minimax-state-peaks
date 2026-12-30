module

public import PeakReview.Proofs.Edge16S081.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,807 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_51 : Block.ok 16 data24_51 :=
  Block.pass (b := (Block.add (Block.part data25_60 1814 2206) (Block.part data25_61 0 2810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_60 1814 2206 (by decide +kernel)) (Block.ok.part holds25_61 0 2810 (by decide +kernel)))

theorem holds24_50 : Block.ok 16 data24_50 :=
  Block.pass (b := (Block.add (Block.part data25_59 770 3250) (Block.part data25_60 0 1814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_59 770 3250 (by decide +kernel)) (Block.ok.part holds25_60 0 1814 (by decide +kernel)))

theorem holds24_49 : Block.ok 16 data24_49 :=
  Block.pass (b := (Block.add (Block.part data25_57 3687 333) (Block.add data25_58 (Block.part data25_59 0 770)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_57 3687 333 (by decide +kernel)) (Block.ok.add holds25_58 (Block.ok.part holds25_59 0 770 (by decide +kernel))))

theorem holds24_48 : Block.ok 16 data24_48 :=
  Block.pass (b := (Block.add (Block.part data25_56 2714 1306) (Block.part data25_57 0 3687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_56 2714 1306 (by decide +kernel)) (Block.ok.part holds25_57 0 3687 (by decide +kernel)))

theorem holds24_47 : Block.ok 16 data24_47 :=
  Block.pass (b := (Block.add (Block.part data25_55 1690 2330) (Block.part data25_56 0 2714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_55 1690 2330 (by decide +kernel)) (Block.ok.part holds25_56 0 2714 (by decide +kernel)))

theorem holds24_46 : Block.ok 16 data24_46 :=
  Block.pass (b := (Block.add (Block.part data25_54 658 3362) (Block.part data25_55 0 1690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_54 658 3362 (by decide +kernel)) (Block.ok.part holds25_55 0 1690 (by decide +kernel)))

theorem holds24_45 : Block.ok 16 data24_45 :=
  Block.pass (b := (Block.add (Block.part data25_52 3876 143) (Block.add data25_53 (Block.part data25_54 0 658)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_52 3876 143 (by decide +kernel)) (Block.ok.add holds25_53 (Block.ok.part holds25_54 0 658 (by decide +kernel))))

theorem holds24_44 : Block.ok 16 data24_44 :=
  Block.pass (b := (Block.add (Block.part data25_51 3141 879) (Block.part data25_52 0 3876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_51 3141 879 (by decide +kernel)) (Block.ok.part holds25_52 0 3876 (by decide +kernel)))

theorem holds24_43 : Block.ok 16 data24_43 :=
  Block.pass (b := (Block.add (Block.part data25_50 2404 1616) (Block.part data25_51 0 3141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_50 2404 1616 (by decide +kernel)) (Block.ok.part holds25_51 0 3141 (by decide +kernel)))

theorem holds24_42 : Block.ok 16 data24_42 :=
  Block.pass (b := (Block.add (Block.part data25_49 1613 2407) (Block.part data25_50 0 2404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_49 1613 2407 (by decide +kernel)) (Block.ok.part holds25_50 0 2404 (by decide +kernel)))

theorem holds24_41 : Block.ok 16 data24_41 :=
  Block.pass (b := (Block.add (Block.part data25_48 785 3235) (Block.part data25_49 0 1613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_48 785 3235 (by decide +kernel)) (Block.ok.part holds25_49 0 1613 (by decide +kernel)))

theorem holds24_40 : Block.ok 16 data24_40 :=
  Block.pass (b := (Block.add (Block.part data25_47 8 4011) (Block.part data25_48 0 785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_47 8 4011 (by decide +kernel)) (Block.ok.part holds25_48 0 785 (by decide +kernel)))

theorem holds24_39 : Block.ok 16 data24_39 :=
  Block.pass (b := (Block.add (Block.part data25_45 3119 901) (Block.add data25_46 (Block.part data25_47 0 8)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_45 3119 901 (by decide +kernel)) (Block.ok.add holds25_46 (Block.ok.part holds25_47 0 8 (by decide +kernel))))

theorem holds24_38 : Block.ok 16 data24_38 :=
  Block.pass (b := (Block.add (Block.part data25_44 2114 1906) (Block.part data25_45 0 3119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_44 2114 1906 (by decide +kernel)) (Block.ok.part holds25_45 0 3119 (by decide +kernel)))

theorem holds24_37 : Block.ok 16 data24_37 :=
  Block.pass (b := (Block.add (Block.part data25_43 977 3043) (Block.part data25_44 0 2114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_43 977 3043 (by decide +kernel)) (Block.ok.part holds25_44 0 2114 (by decide +kernel)))

theorem holds24_36 : Block.ok 16 data24_36 :=
  Block.pass (b := (Block.add (Block.part data25_41 3869 151) (Block.add data25_42 (Block.part data25_43 0 977)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_41 3869 151 (by decide +kernel)) (Block.ok.add holds25_42 (Block.ok.part holds25_43 0 977 (by decide +kernel))))

theorem holds24_35 : Block.ok 16 data24_35 :=
  Block.pass (b := (Block.add (Block.part data25_40 2801 1219) (Block.part data25_41 0 3869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_40 2801 1219 (by decide +kernel)) (Block.ok.part holds25_41 0 3869 (by decide +kernel)))

theorem holds24_34 : Block.ok 16 data24_34 :=
  Block.pass (b := (Block.add (Block.part data25_39 1756 2264) (Block.part data25_40 0 2801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_39 1756 2264 (by decide +kernel)) (Block.ok.part holds25_40 0 2801 (by decide +kernel)))

theorem holds24_33 : Block.ok 16 data24_33 :=
  Block.pass (b := (Block.add (Block.part data25_38 679 3341) (Block.part data25_39 0 1756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_38 679 3341 (by decide +kernel)) (Block.ok.part holds25_39 0 1756 (by decide +kernel)))

theorem holds24_32 : Block.ok 16 data24_32 :=
  Block.pass (b := (Block.add (Block.part data25_36 3569 451) (Block.add data25_37 (Block.part data25_38 0 679)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_36 3569 451 (by decide +kernel)) (Block.ok.add holds25_37 (Block.ok.part holds25_38 0 679 (by decide +kernel))))

theorem holds24_31 : Block.ok 16 data24_31 :=
  Block.pass (b := (Block.add (Block.part data25_35 2363 1657) (Block.part data25_36 0 3569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_35 2363 1657 (by decide +kernel)) (Block.ok.part holds25_36 0 3569 (by decide +kernel)))

theorem holds24_30 : Block.ok 16 data24_30 :=
  Block.pass (b := (Block.add (Block.part data25_34 1234 2786) (Block.part data25_35 0 2363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_34 1234 2786 (by decide +kernel)) (Block.ok.part holds25_35 0 2363 (by decide +kernel)))

theorem holds24_29 : Block.ok 16 data24_29 :=
  Block.pass (b := (Block.add (Block.part data25_32 4019 1) (Block.add data25_33 (Block.part data25_34 0 1234)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_32 4019 1 (by decide +kernel)) (Block.ok.add holds25_33 (Block.ok.part holds25_34 0 1234 (by decide +kernel))))

theorem holds24_28 : Block.ok 16 data24_28 :=
  Block.pass (b := (Block.add (Block.part data25_31 2873 1146) (Block.part data25_32 0 4019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_31 2873 1146 (by decide +kernel)) (Block.ok.part holds25_32 0 4019 (by decide +kernel)))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part data25_30 1795 2225) (Block.part data25_31 0 2873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_30 1795 2225 (by decide +kernel)) (Block.ok.part holds25_31 0 2873 (by decide +kernel)))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part data25_29 746 3274) (Block.part data25_30 0 1795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_29 746 3274 (by decide +kernel)) (Block.ok.part holds25_30 0 1795 (by decide +kernel)))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part data25_27 3862 158) (Block.add data25_28 (Block.part data25_29 0 746)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_27 3862 158 (by decide +kernel)) (Block.ok.add holds25_28 (Block.ok.part holds25_29 0 746 (by decide +kernel))))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part data25_26 3023 996) (Block.part data25_27 0 3862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_26 3023 996 (by decide +kernel)) (Block.ok.part holds25_27 0 3862 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_25 2271 1749) (Block.part data25_26 0 3023))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_25 2271 1749 (by decide +kernel)) (Block.ok.part holds25_26 0 3023 (by decide +kernel)))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_24 1465 2555) (Block.part data25_25 0 2271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_24 1465 2555 (by decide +kernel)) (Block.ok.part holds25_25 0 2271 (by decide +kernel)))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_23 722 3298) (Block.part data25_24 0 1465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_23 722 3298 (by decide +kernel)) (Block.ok.part holds25_24 0 1465 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_22 129 3891) (Block.part data25_23 0 722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_22 129 3891 (by decide +kernel)) (Block.ok.part holds25_23 0 722 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_20 3562 458) (Block.add data25_21 (Block.part data25_22 0 129)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_20 3562 458 (by decide +kernel)) (Block.ok.add holds25_21 (Block.ok.part holds25_22 0 129 (by decide +kernel))))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part data25_19 2872 1148) (Block.part data25_20 0 3562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 2872 1148 (by decide +kernel)) (Block.ok.part holds25_20 0 3562 (by decide +kernel)))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_18 2215 1805) (Block.part data25_19 0 2872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_18 2215 1805 (by decide +kernel)) (Block.ok.part holds25_19 0 2872 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_17 1529 2491) (Block.part data25_18 0 2215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_17 1529 2491 (by decide +kernel)) (Block.ok.part holds25_18 0 2215 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_16 1004 3016) (Block.part data25_17 0 1529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 1004 3016 (by decide +kernel)) (Block.ok.part holds25_17 0 1529 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_15 501 3518) (Block.part data25_16 0 1004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 501 3518 (by decide +kernel)) (Block.ok.part holds25_16 0 1004 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_13 4010 10) (Block.add data25_14 (Block.part data25_15 0 501)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 4010 10 (by decide +kernel)) (Block.ok.add holds25_14 (Block.ok.part holds25_15 0 501 (by decide +kernel))))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_12 3357 663) (Block.part data25_13 0 4010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 3357 663 (by decide +kernel)) (Block.ok.part holds25_13 0 4010 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_11 2751 1269) (Block.part data25_12 0 3357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 2751 1269 (by decide +kernel)) (Block.ok.part holds25_12 0 3357 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_10 2184 1835) (Block.part data25_11 0 2751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 2184 1835 (by decide +kernel)) (Block.ok.part holds25_11 0 2751 (by decide +kernel)))
