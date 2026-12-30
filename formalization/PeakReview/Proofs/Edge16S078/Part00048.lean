module

public import PeakReview.Proofs.Edge16S078.Part00041

/-! Terminal root 16. The kernel checks every transition on 167,414 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_40 3776 216) (Block.add data19_41 (Block.part data19_42 0 168)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 3776 216 (by decide +kernel)) (Block.ok.add holds19_41 (Block.ok.part holds19_42 0 168 (by decide +kernel))))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_39 3077 915) (Block.part data19_40 0 3776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 3077 915 (by decide +kernel)) (Block.ok.part holds19_40 0 3776 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_38 2556 1436) (Block.part data19_39 0 3077))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 2556 1436 (by decide +kernel)) (Block.ok.part holds19_39 0 3077 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_37 1853 2139) (Block.part data19_38 0 2556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 1853 2139 (by decide +kernel)) (Block.ok.part holds19_38 0 2556 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_36 1230 2762) (Block.part data19_37 0 1853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 1230 2762 (by decide +kernel)) (Block.ok.part holds19_37 0 1853 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_35 538 3454) (Block.part data19_36 0 1230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 538 3454 (by decide +kernel)) (Block.ok.part holds19_36 0 1230 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_34 17 3975) (Block.part data19_35 0 538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 17 3975 (by decide +kernel)) (Block.ok.part holds19_35 0 538 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_32 3502 490) (Block.add data19_33 (Block.part data19_34 0 17)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 3502 490 (by decide +kernel)) (Block.ok.add holds19_33 (Block.ok.part holds19_34 0 17 (by decide +kernel))))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_31 3094 898) (Block.part data19_32 0 3502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 3094 898 (by decide +kernel)) (Block.ok.part holds19_32 0 3502 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_30 2615 1377) (Block.part data19_31 0 3094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 2615 1377 (by decide +kernel)) (Block.ok.part holds19_31 0 3094 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_29 1954 2038) (Block.part data19_30 0 2615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 1954 2038 (by decide +kernel)) (Block.ok.part holds19_30 0 2615 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_28 1280 2712) (Block.part data19_29 0 1954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 1280 2712 (by decide +kernel)) (Block.ok.part holds19_29 0 1954 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_27 595 3397) (Block.part data19_28 0 1280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 595 3397 (by decide +kernel)) (Block.ok.part holds19_28 0 1280 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_25 3943 49) (Block.add data19_26 (Block.part data19_27 0 595)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 3943 49 (by decide +kernel)) (Block.ok.add holds19_26 (Block.ok.part holds19_27 0 595 (by decide +kernel))))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_24 3371 621) (Block.part data19_25 0 3943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 3371 621 (by decide +kernel)) (Block.ok.part holds19_25 0 3943 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_23 2603 1389) (Block.part data19_24 0 3371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 2603 1389 (by decide +kernel)) (Block.ok.part holds19_24 0 3371 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_22 1994 1999) (Block.part data19_23 0 2603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 1994 1999 (by decide +kernel)) (Block.ok.part holds19_23 0 2603 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_21 1453 2539) (Block.part data19_22 0 1994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 1453 2539 (by decide +kernel)) (Block.ok.part holds19_22 0 1994 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_20 866 3126) (Block.part data19_21 0 1453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 866 3126 (by decide +kernel)) (Block.ok.part holds19_21 0 1453 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_19 323 3669) (Block.part data19_20 0 866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 323 3669 (by decide +kernel)) (Block.ok.part holds19_20 0 866 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_17 3765 227) (Block.add data19_18 (Block.part data19_19 0 323)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 3765 227 (by decide +kernel)) (Block.ok.add holds19_18 (Block.ok.part holds19_19 0 323 (by decide +kernel))))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_16 3160 832) (Block.part data19_17 0 3765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 3160 832 (by decide +kernel)) (Block.ok.part holds19_17 0 3765 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_15 2681 1311) (Block.part data19_16 0 3160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 2681 1311 (by decide +kernel)) (Block.ok.part holds19_16 0 3160 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_14 2082 1910) (Block.part data19_15 0 2681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2082 1910 (by decide +kernel)) (Block.ok.part holds19_15 0 2681 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_13 1607 2385) (Block.part data19_14 0 2082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 1607 2385 (by decide +kernel)) (Block.ok.part holds19_14 0 2082 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_12 1155 2837) (Block.part data19_13 0 1607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 1155 2837 (by decide +kernel)) (Block.ok.part holds19_13 0 1607 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_11 621 3372) (Block.part data19_12 0 1155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 621 3372 (by decide +kernel)) (Block.ok.part holds19_12 0 1155 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_10 238 3754) (Block.part data19_11 0 621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 238 3754 (by decide +kernel)) (Block.ok.part holds19_11 0 621 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 3577 415) (Block.add data19_9 (Block.part data19_10 0 238)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3577 415 (by decide +kernel)) (Block.ok.add holds19_9 (Block.ok.part holds19_10 0 238 (by decide +kernel))))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 3086 906) (Block.part data19_8 0 3577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3086 906 (by decide +kernel)) (Block.ok.part holds19_8 0 3577 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 2754 1238) (Block.part data19_7 0 3086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 2754 1238 (by decide +kernel)) (Block.ok.part holds19_7 0 3086 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 2505 1487) (Block.part data19_6 0 2754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 2505 1487 (by decide +kernel)) (Block.ok.part holds19_6 0 2754 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 2188 1804) (Block.part data19_5 0 2505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 2188 1804 (by decide +kernel)) (Block.ok.part holds19_5 0 2505 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 1716 2276) (Block.part data19_4 0 2188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1716 2276 (by decide +kernel)) (Block.ok.part holds19_4 0 2188 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 1193 2799) (Block.part data19_3 0 1716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1193 2799 (by decide +kernel)) (Block.ok.part holds19_3 0 1716 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 654 3338) (Block.part data19_2 0 1193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 654 3338 (by decide +kernel)) (Block.ok.part holds19_2 0 1193 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 654))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 654 (by decide +kernel)))

theorem holds17_66 : Block.ok 16 data17_66 :=
  Block.pass (b := (Block.add (Block.part data18_84 2489 1497) data18_85)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_84 2489 1497 (by decide +kernel)) holds18_85)

theorem holds17_65 : Block.ok 16 data17_65 :=
  Block.pass (b := (Block.add (Block.part data18_83 1060 2927) (Block.part data18_84 0 2489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_83 1060 2927 (by decide +kernel)) (Block.ok.part holds18_84 0 2489 (by decide +kernel)))

theorem holds17_64 : Block.ok 16 data17_64 :=
  Block.pass (b := (Block.add (Block.part data18_81 3678 308) (Block.add data18_82 (Block.part data18_83 0 1060)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_81 3678 308 (by decide +kernel)) (Block.ok.add holds18_82 (Block.ok.part holds18_83 0 1060 (by decide +kernel))))

theorem holds17_63 : Block.ok 16 data17_63 :=
  Block.pass (b := (Block.add (Block.part data18_80 2310 1677) (Block.part data18_81 0 3678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_80 2310 1677 (by decide +kernel)) (Block.ok.part holds18_81 0 3678 (by decide +kernel)))

theorem holds17_62 : Block.ok 16 data17_62 :=
  Block.pass (b := (Block.add (Block.part data18_79 1032 2954) (Block.part data18_80 0 2310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_79 1032 2954 (by decide +kernel)) (Block.ok.part holds18_80 0 2310 (by decide +kernel)))
