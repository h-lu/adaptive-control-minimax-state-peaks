module

public import PeakReview.Proofs.Edge16S081.Part00055

/-! Terminal root 16. The kernel checks every transition on 168,204 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_18 737 3251) (Block.part data21_19 0 1051))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 737 3251 (by decide +kernel)) (Block.ok.part holds21_19 0 1051 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_17 396 3591) (Block.part data21_18 0 737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 396 3591 (by decide +kernel)) (Block.ok.part holds21_18 0 737 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_16 166 3821) (Block.part data21_17 0 396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 166 3821 (by decide +kernel)) (Block.ok.part holds21_17 0 396 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_15 54 3934) (Block.part data21_16 0 166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 54 3934 (by decide +kernel)) (Block.ok.part holds21_16 0 166 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_13 3924 63) (Block.add data21_14 (Block.part data21_15 0 54)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 3924 63 (by decide +kernel)) (Block.ok.add holds21_14 (Block.ok.part holds21_15 0 54 (by decide +kernel))))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_12 3737 251) (Block.part data21_13 0 3924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3737 251 (by decide +kernel)) (Block.ok.part holds21_13 0 3924 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_11 3763 224) (Block.part data21_12 0 3737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 3763 224 (by decide +kernel)) (Block.ok.part holds21_12 0 3737 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_10 3770 217) (Block.part data21_11 0 3763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 3770 217 (by decide +kernel)) (Block.ok.part holds21_11 0 3763 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_9 3676 312) (Block.part data21_10 0 3770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3676 312 (by decide +kernel)) (Block.ok.part holds21_10 0 3770 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_8 3542 445) (Block.part data21_9 0 3676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3542 445 (by decide +kernel)) (Block.ok.part holds21_9 0 3676 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_7 3347 640) (Block.part data21_8 0 3542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 3347 640 (by decide +kernel)) (Block.ok.part holds21_8 0 3542 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 3193 795) (Block.part data21_7 0 3347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3193 795 (by decide +kernel)) (Block.ok.part holds21_7 0 3347 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 3073 914) (Block.part data21_6 0 3193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3073 914 (by decide +kernel)) (Block.ok.part holds21_6 0 3193 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 3024 963) (Block.part data21_5 0 3073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3024 963 (by decide +kernel)) (Block.ok.part holds21_5 0 3073 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 2980 1008) (Block.part data21_4 0 3024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2980 1008 (by decide +kernel)) (Block.ok.part holds21_4 0 3024 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 3011 976) (Block.part data21_3 0 2980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3011 976 (by decide +kernel)) (Block.ok.part holds21_3 0 2980 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 3226 761) (Block.part data21_2 0 3011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3226 761 (by decide +kernel)) (Block.ok.part holds21_2 0 3011 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3584 403) (Block.part data21_1 0 3226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3584 403 (by decide +kernel)) (Block.ok.part holds21_1 0 3226 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3584)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3584 (by decide +kernel))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_53 3904 123) data20_54)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 3904 123 (by decide +kernel)) holds20_54)

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_52 3662 364) (Block.part data20_53 0 3904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 3662 364 (by decide +kernel)) (Block.ok.part holds20_53 0 3904 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_51 3297 730) (Block.part data20_52 0 3662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 3297 730 (by decide +kernel)) (Block.ok.part holds20_52 0 3662 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_50 2813 1214) (Block.part data20_51 0 3297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 2813 1214 (by decide +kernel)) (Block.ok.part holds20_51 0 3297 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_49 2272 1754) (Block.part data20_50 0 2813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 2272 1754 (by decide +kernel)) (Block.ok.part holds20_50 0 2813 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_48 1863 2164) (Block.part data20_49 0 2272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 1863 2164 (by decide +kernel)) (Block.ok.part holds20_49 0 2272 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_47 1449 2577) (Block.part data20_48 0 1863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 1449 2577 (by decide +kernel)) (Block.ok.part holds20_48 0 1863 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_46 841 3186) (Block.part data20_47 0 1449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 841 3186 (by decide +kernel)) (Block.ok.part holds20_47 0 1449 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_45 427 3600) (Block.part data20_46 0 841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 427 3600 (by decide +kernel)) (Block.ok.part holds20_46 0 841 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_43 3851 176) (Block.add data20_44 (Block.part data20_45 0 427)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 3851 176 (by decide +kernel)) (Block.ok.add holds20_44 (Block.ok.part holds20_45 0 427 (by decide +kernel))))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_42 3598 429) (Block.part data20_43 0 3851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 3598 429 (by decide +kernel)) (Block.ok.part holds20_43 0 3851 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_41 3266 760) (Block.part data20_42 0 3598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 3266 760 (by decide +kernel)) (Block.ok.part holds20_42 0 3598 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_40 2752 1275) (Block.part data20_41 0 3266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 2752 1275 (by decide +kernel)) (Block.ok.part holds20_41 0 3266 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_39 2150 1876) (Block.part data20_40 0 2752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 2150 1876 (by decide +kernel)) (Block.ok.part holds20_40 0 2752 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_38 1385 2642) (Block.part data20_39 0 2150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 1385 2642 (by decide +kernel)) (Block.ok.part holds20_39 0 2150 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_37 928 3099) (Block.part data20_38 0 1385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 928 3099 (by decide +kernel)) (Block.ok.part holds20_38 0 1385 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_36 605 3421) (Block.part data20_37 0 928))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 605 3421 (by decide +kernel)) (Block.ok.part holds20_37 0 928 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_35 391 3636) (Block.part data20_36 0 605))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 391 3636 (by decide +kernel)) (Block.ok.part holds20_36 0 605 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_34 95 3931) (Block.part data20_35 0 391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 95 3931 (by decide +kernel)) (Block.ok.part holds20_35 0 391 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_32 3942 85) (Block.add data20_33 (Block.part data20_34 0 95)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 3942 85 (by decide +kernel)) (Block.ok.add holds20_33 (Block.ok.part holds20_34 0 95 (by decide +kernel))))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_31 3520 506) (Block.part data20_32 0 3942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 3520 506 (by decide +kernel)) (Block.ok.part holds20_32 0 3942 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_30 3157 870) (Block.part data20_31 0 3520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 3157 870 (by decide +kernel)) (Block.ok.part holds20_31 0 3520 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_29 2682 1345) (Block.part data20_30 0 3157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 2682 1345 (by decide +kernel)) (Block.ok.part holds20_30 0 3157 (by decide +kernel)))
