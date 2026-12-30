module

public import PeakReview.Proofs.Edge16S107.Part00074

/-! Terminal root 16. The kernel checks every transition on 167,094 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_29 1659 2347) (Block.part data17_30 0 3364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 1659 2347 (by decide +kernel)) (Block.ok.part holds17_30 0 3364 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_27 3896 110) (Block.add data17_28 (Block.part data17_29 0 1659)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 3896 110 (by decide +kernel)) (Block.ok.add holds17_28 (Block.ok.part holds17_29 0 1659 (by decide +kernel))))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_26 2159 1847) (Block.part data17_27 0 3896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 2159 1847 (by decide +kernel)) (Block.ok.part holds17_27 0 3896 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_25 436 3569) (Block.part data17_26 0 2159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 436 3569 (by decide +kernel)) (Block.ok.part holds17_26 0 2159 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_23 2739 1267) (Block.add data17_24 (Block.part data17_25 0 436)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 2739 1267 (by decide +kernel)) (Block.ok.add holds17_24 (Block.ok.part holds17_25 0 436 (by decide +kernel))))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_22 1190 2816) (Block.part data17_23 0 2739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 1190 2816 (by decide +kernel)) (Block.ok.part holds17_23 0 2739 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_20 3598 408) (Block.add data17_21 (Block.part data17_22 0 1190)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 3598 408 (by decide +kernel)) (Block.ok.add holds17_21 (Block.ok.part holds17_22 0 1190 (by decide +kernel))))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_19 1962 2044) (Block.part data17_20 0 3598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 1962 2044 (by decide +kernel)) (Block.ok.part holds17_20 0 3598 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_18 268 3737) (Block.part data17_19 0 1962))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 268 3737 (by decide +kernel)) (Block.ok.part holds17_19 0 1962 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_16 2661 1345) (Block.add data17_17 (Block.part data17_18 0 268)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 2661 1345 (by decide +kernel)) (Block.ok.add holds17_17 (Block.ok.part holds17_18 0 268 (by decide +kernel))))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_15 984 3021) (Block.part data17_16 0 2661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 984 3021 (by decide +kernel)) (Block.ok.part holds17_16 0 2661 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_13 3352 654) (Block.add data17_14 (Block.part data17_15 0 984)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 3352 654 (by decide +kernel)) (Block.ok.add holds17_14 (Block.ok.part holds17_15 0 984 (by decide +kernel))))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_12 1729 2276) (Block.part data17_13 0 3352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 1729 2276 (by decide +kernel)) (Block.ok.part holds17_13 0 3352 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_11 135 3871) (Block.part data17_12 0 1729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 135 3871 (by decide +kernel)) (Block.ok.part holds17_12 0 1729 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_9 2505 1500) (Block.add data17_10 (Block.part data17_11 0 135)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 2505 1500 (by decide +kernel)) (Block.ok.add holds17_10 (Block.ok.part holds17_11 0 135 (by decide +kernel))))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_8 1035 2971) (Block.part data17_9 0 2505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 1035 2971 (by decide +kernel)) (Block.ok.part holds17_9 0 2505 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 3504 501) (Block.add data17_7 (Block.part data17_8 0 1035)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 3504 501 (by decide +kernel)) (Block.ok.add holds17_7 (Block.ok.part holds17_8 0 1035 (by decide +kernel))))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 2026 1980) (Block.part data17_6 0 3504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 2026 1980 (by decide +kernel)) (Block.ok.part holds17_6 0 3504 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_4 685 3321) (Block.part data17_5 0 2026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 685 3321 (by decide +kernel)) (Block.ok.part holds17_5 0 2026 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 3128 878) (Block.add data17_3 (Block.part data17_4 0 685)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 3128 878 (by decide +kernel)) (Block.ok.add holds17_3 (Block.ok.part holds17_4 0 685 (by decide +kernel))))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1578 2428) (Block.part data17_2 0 3128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1578 2428 (by decide +kernel)) (Block.ok.part holds17_2 0 3128 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1578 (by decide +kernel)))

theorem holds15_32 : Block.ok 16 data15_32 :=
  Block.pass (b := (Block.add (Block.part data16_47 2252 1702) data16_48)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_47 2252 1702 (by decide +kernel)) holds16_48)

theorem holds15_31 : Block.ok 16 data15_31 :=
  Block.pass (b := (Block.add (Block.part data16_46 605 3350) (Block.part data16_47 0 2252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_46 605 3350 (by decide +kernel)) (Block.ok.part holds16_47 0 2252 (by decide +kernel)))

theorem holds15_30 : Block.ok 16 data15_30 :=
  Block.pass (b := (Block.add (Block.part data16_44 2826 1128) (Block.add data16_45 (Block.part data16_46 0 605)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_44 2826 1128 (by decide +kernel)) (Block.ok.add holds16_45 (Block.ok.part holds16_46 0 605 (by decide +kernel))))

theorem holds15_29 : Block.ok 16 data15_29 :=
  Block.pass (b := (Block.add (Block.part data16_43 1088 2867) (Block.part data16_44 0 2826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_43 1088 2867 (by decide +kernel)) (Block.ok.part holds16_44 0 2826 (by decide +kernel)))

theorem holds15_28 : Block.ok 16 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_41 3085 869) (Block.add data16_42 (Block.part data16_43 0 1088)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_41 3085 869 (by decide +kernel)) (Block.ok.add holds16_42 (Block.ok.part holds16_43 0 1088 (by decide +kernel))))

theorem holds15_27 : Block.ok 16 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_40 1111 2844) (Block.part data16_41 0 3085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_40 1111 2844 (by decide +kernel)) (Block.ok.part holds16_41 0 3085 (by decide +kernel)))

theorem holds15_26 : Block.ok 16 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_38 3123 831) (Block.add data16_39 (Block.part data16_40 0 1111)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_38 3123 831 (by decide +kernel)) (Block.ok.add holds16_39 (Block.ok.part holds16_40 0 1111 (by decide +kernel))))

theorem holds15_25 : Block.ok 16 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_37 1079 2876) (Block.part data16_38 0 3123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_37 1079 2876 (by decide +kernel)) (Block.ok.part holds16_38 0 3123 (by decide +kernel)))

theorem holds15_24 : Block.ok 16 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_35 3096 858) (Block.add data16_36 (Block.part data16_37 0 1079)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_35 3096 858 (by decide +kernel)) (Block.ok.add holds16_36 (Block.ok.part holds16_37 0 1079 (by decide +kernel))))

theorem holds15_23 : Block.ok 16 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_34 1088 2867) (Block.part data16_35 0 3096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_34 1088 2867 (by decide +kernel)) (Block.ok.part holds16_35 0 3096 (by decide +kernel)))

theorem holds15_22 : Block.ok 16 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_32 3013 941) (Block.add data16_33 (Block.part data16_34 0 1088)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_32 3013 941 (by decide +kernel)) (Block.ok.add holds16_33 (Block.ok.part holds16_34 0 1088 (by decide +kernel))))

theorem holds15_21 : Block.ok 16 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_31 875 3080) (Block.part data16_32 0 3013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_31 875 3080 (by decide +kernel)) (Block.ok.part holds16_32 0 3013 (by decide +kernel)))

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_29 2791 1163) (Block.add data16_30 (Block.part data16_31 0 875)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 2791 1163 (by decide +kernel)) (Block.ok.add holds16_30 (Block.ok.part holds16_31 0 875 (by decide +kernel))))

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_28 866 3089) (Block.part data16_29 0 2791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 866 3089 (by decide +kernel)) (Block.ok.part holds16_29 0 2791 (by decide +kernel)))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_26 2883 1071) (Block.add data16_27 (Block.part data16_28 0 866)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 2883 1071 (by decide +kernel)) (Block.ok.add holds16_27 (Block.ok.part holds16_28 0 866 (by decide +kernel))))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_25 901 3054) (Block.part data16_26 0 2883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 901 3054 (by decide +kernel)) (Block.ok.part holds16_26 0 2883 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_23 2856 1099) (Block.add data16_24 (Block.part data16_25 0 901)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 2856 1099 (by decide +kernel)) (Block.ok.add holds16_24 (Block.ok.part holds16_25 0 901 (by decide +kernel))))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_22 895 3059) (Block.part data16_23 0 2856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 895 3059 (by decide +kernel)) (Block.ok.part holds16_23 0 2856 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_20 3096 859) (Block.add data16_21 (Block.part data16_22 0 895)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 3096 859 (by decide +kernel)) (Block.ok.add holds16_21 (Block.ok.part holds16_22 0 895 (by decide +kernel))))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_19 1200 2754) (Block.part data16_20 0 3096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 1200 2754 (by decide +kernel)) (Block.ok.part holds16_20 0 3096 (by decide +kernel)))
