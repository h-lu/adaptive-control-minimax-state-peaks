module

public import PeakReview.Proofs.Edge16S111.Part00048

/-! Terminal root 16. The kernel checks every transition on 167,640 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S111
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_25 1966 1998) (Block.part data21_26 0 1966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 1966 1998 (by decide +kernel)) (Block.ok.part holds21_26 0 1966 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_24 2184 1780) (Block.part data21_25 0 1966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 2184 1780 (by decide +kernel)) (Block.ok.part holds21_25 0 1966 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_23 2172 1792) (Block.part data21_24 0 2184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 2172 1792 (by decide +kernel)) (Block.ok.part holds21_24 0 2184 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_22 2211 1752) (Block.part data21_23 0 2172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 2211 1752 (by decide +kernel)) (Block.ok.part holds21_23 0 2172 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_21 2207 1757) (Block.part data21_22 0 2211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 2207 1757 (by decide +kernel)) (Block.ok.part holds21_22 0 2211 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_20 2179 1785) (Block.part data21_21 0 2207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 2179 1785 (by decide +kernel)) (Block.ok.part holds21_21 0 2207 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_19 2117 1847) (Block.part data21_20 0 2179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 2117 1847 (by decide +kernel)) (Block.ok.part holds21_20 0 2179 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_18 2094 1870) (Block.part data21_19 0 2117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 2094 1870 (by decide +kernel)) (Block.ok.part holds21_19 0 2117 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_17 2459 1504) (Block.part data21_18 0 2094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 2459 1504 (by decide +kernel)) (Block.ok.part holds21_18 0 2094 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_16 2656 1308) (Block.part data21_17 0 2459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 2656 1308 (by decide +kernel)) (Block.ok.part holds21_17 0 2459 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_15 2706 1258) (Block.part data21_16 0 2656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 2706 1258 (by decide +kernel)) (Block.ok.part holds21_16 0 2656 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_14 2631 1333) (Block.part data21_15 0 2706))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 2631 1333 (by decide +kernel)) (Block.ok.part holds21_15 0 2706 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_13 2656 1307) (Block.part data21_14 0 2631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2656 1307 (by decide +kernel)) (Block.ok.part holds21_14 0 2631 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_12 3010 954) (Block.part data21_13 0 2656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3010 954 (by decide +kernel)) (Block.ok.part holds21_13 0 2656 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_11 2922 1042) (Block.part data21_12 0 3010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2922 1042 (by decide +kernel)) (Block.ok.part holds21_12 0 3010 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_10 2793 1171) (Block.part data21_11 0 2922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2793 1171 (by decide +kernel)) (Block.ok.part holds21_11 0 2922 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_9 2499 1465) (Block.part data21_10 0 2793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2499 1465 (by decide +kernel)) (Block.ok.part holds21_10 0 2793 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_8 2249 1714) (Block.part data21_9 0 2499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 2249 1714 (by decide +kernel)) (Block.ok.part holds21_9 0 2499 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_7 1909 2055) (Block.part data21_8 0 2249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1909 2055 (by decide +kernel)) (Block.ok.part holds21_8 0 2249 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_6 1582 2382) (Block.part data21_7 0 1909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1582 2382 (by decide +kernel)) (Block.ok.part holds21_7 0 1909 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_5 1371 2593) (Block.part data21_6 0 1582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 1371 2593 (by decide +kernel)) (Block.ok.part holds21_6 0 1582 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_4 1229 2734) (Block.part data21_5 0 1371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1229 2734 (by decide +kernel)) (Block.ok.part holds21_5 0 1371 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_3 1151 2813) (Block.part data21_4 0 1229))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1151 2813 (by decide +kernel)) (Block.ok.part holds21_4 0 1229 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_2 892 3072) (Block.part data21_3 0 1151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 892 3072 (by decide +kernel)) (Block.ok.part holds21_3 0 1151 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 492 3472) (Block.part data21_2 0 892))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 492 3472 (by decide +kernel)) (Block.ok.part holds21_2 0 892 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 492))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 492 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.part data20_54 1072 2902)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_54 1072 2902 (by decide +kernel))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_53 1977 1996) (Block.part data20_54 0 1072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 1977 1996 (by decide +kernel)) (Block.ok.part holds20_54 0 1072 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_52 2681 1293) (Block.part data20_53 0 1977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 2681 1293 (by decide +kernel)) (Block.ok.part holds20_53 0 1977 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_51 3220 753) (Block.part data20_52 0 2681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 3220 753 (by decide +kernel)) (Block.ok.part holds20_52 0 2681 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_50 3567 407) (Block.part data20_51 0 3220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 3567 407 (by decide +kernel)) (Block.ok.part holds20_51 0 3220 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_49 3784 189) (Block.part data20_50 0 3567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 3784 189 (by decide +kernel)) (Block.ok.part holds20_50 0 3567 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.part data20_49 20 3764)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_49 20 3764 (by decide +kernel))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_48 34 3940) (Block.part data20_49 0 20))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 34 3940 (by decide +kernel)) (Block.ok.part holds20_49 0 20 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_47 46 3927) (Block.part data20_48 0 34))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 46 3927 (by decide +kernel)) (Block.ok.part holds20_48 0 34 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_46 120 3854) (Block.part data20_47 0 46))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 120 3854 (by decide +kernel)) (Block.ok.part holds20_47 0 46 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_45 115 3858) (Block.part data20_46 0 120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 115 3858 (by decide +kernel)) (Block.ok.part holds20_46 0 120 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_44 36 3938) (Block.part data20_45 0 115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 36 3938 (by decide +kernel)) (Block.ok.part holds20_45 0 115 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_43 8 3965) (Block.part data20_44 0 36))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 8 3965 (by decide +kernel)) (Block.ok.part holds20_44 0 36 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_41 3970 3) (Block.add data20_42 (Block.part data20_43 0 8)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 3970 3 (by decide +kernel)) (Block.ok.add holds20_42 (Block.ok.part holds20_43 0 8 (by decide +kernel))))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_40 3874 100) (Block.part data20_41 0 3970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 3874 100 (by decide +kernel)) (Block.ok.part holds20_41 0 3970 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_39 3765 208) (Block.part data20_40 0 3874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 3765 208 (by decide +kernel)) (Block.ok.part holds20_40 0 3874 (by decide +kernel)))
