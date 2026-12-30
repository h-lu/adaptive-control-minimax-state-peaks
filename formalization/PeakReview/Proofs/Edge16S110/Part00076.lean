module

public import PeakReview.Proofs.Edge16S110.Part00069

/-! Terminal root 16. The kernel checks every transition on 166,319 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_32 : Block.ok 16 data15_32 :=
  Block.pass (b := (Block.add (Block.part data16_47 2205 1803) (Block.add data16_48 (Block.part data16_49 0 206)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_47 2205 1803 (by decide +kernel)) (Block.ok.add holds16_48 (Block.ok.part holds16_49 0 206 (by decide +kernel))))

theorem holds15_31 : Block.ok 16 data15_31 :=
  Block.pass (b := (Block.add (Block.part data16_46 137 3870) (Block.part data16_47 0 2205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_46 137 3870 (by decide +kernel)) (Block.ok.part holds16_47 0 2205 (by decide +kernel)))

theorem holds15_30 : Block.ok 16 data15_30 :=
  Block.pass (b := (Block.add (Block.part data16_44 1951 2056) (Block.add data16_45 (Block.part data16_46 0 137)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_44 1951 2056 (by decide +kernel)) (Block.ok.add holds16_45 (Block.ok.part holds16_46 0 137 (by decide +kernel))))

theorem holds15_29 : Block.ok 16 data15_29 :=
  Block.pass (b := (Block.add (Block.part data16_42 3780 228) (Block.add data16_43 (Block.part data16_44 0 1951)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_42 3780 228 (by decide +kernel)) (Block.ok.add holds16_43 (Block.ok.part holds16_44 0 1951 (by decide +kernel))))

theorem holds15_28 : Block.ok 16 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_41 1608 2399) (Block.part data16_42 0 3780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_41 1608 2399 (by decide +kernel)) (Block.ok.part holds16_42 0 3780 (by decide +kernel)))

theorem holds15_27 : Block.ok 16 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_39 3439 568) (Block.add data16_40 (Block.part data16_41 0 1608)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_39 3439 568 (by decide +kernel)) (Block.ok.add holds16_40 (Block.ok.part holds16_41 0 1608 (by decide +kernel))))

theorem holds15_26 : Block.ok 16 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_38 1287 2720) (Block.part data16_39 0 3439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_38 1287 2720 (by decide +kernel)) (Block.ok.part holds16_39 0 3439 (by decide +kernel)))

theorem holds15_25 : Block.ok 16 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_36 3165 843) (Block.add data16_37 (Block.part data16_38 0 1287)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_36 3165 843 (by decide +kernel)) (Block.ok.add holds16_37 (Block.ok.part holds16_38 0 1287 (by decide +kernel))))

theorem holds15_24 : Block.ok 16 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_35 1100 2907) (Block.part data16_36 0 3165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_35 1100 2907 (by decide +kernel)) (Block.ok.part holds16_36 0 3165 (by decide +kernel)))

theorem holds15_23 : Block.ok 16 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_33 2979 1028) (Block.add data16_34 (Block.part data16_35 0 1100)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_33 2979 1028 (by decide +kernel)) (Block.ok.add holds16_34 (Block.ok.part holds16_35 0 1100 (by decide +kernel))))

theorem holds15_22 : Block.ok 16 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_32 879 3128) (Block.part data16_33 0 2979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_32 879 3128 (by decide +kernel)) (Block.ok.part holds16_33 0 2979 (by decide +kernel)))

theorem holds15_21 : Block.ok 16 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_30 2648 1359) (Block.add data16_31 (Block.part data16_32 0 879)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_30 2648 1359 (by decide +kernel)) (Block.ok.add holds16_31 (Block.ok.part holds16_32 0 879 (by decide +kernel))))

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_29 573 3434) (Block.part data16_30 0 2648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 573 3434 (by decide +kernel)) (Block.ok.part holds16_30 0 2648 (by decide +kernel)))

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_27 2487 1520) (Block.add data16_28 (Block.part data16_29 0 573)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 2487 1520 (by decide +kernel)) (Block.ok.add holds16_28 (Block.ok.part holds16_29 0 573 (by decide +kernel))))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_26 380 3628) (Block.part data16_27 0 2487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 380 3628 (by decide +kernel)) (Block.ok.part holds16_27 0 2487 (by decide +kernel)))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_24 2396 1611) (Block.add data16_25 (Block.part data16_26 0 380)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 2396 1611 (by decide +kernel)) (Block.ok.add holds16_25 (Block.ok.part holds16_26 0 380 (by decide +kernel))))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_23 494 3513) (Block.part data16_24 0 2396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 494 3513 (by decide +kernel)) (Block.ok.part holds16_24 0 2396 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_21 2716 1292) (Block.add data16_22 (Block.part data16_23 0 494)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 2716 1292 (by decide +kernel)) (Block.ok.add holds16_22 (Block.ok.part holds16_23 0 494 (by decide +kernel))))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_20 881 3126) (Block.part data16_21 0 2716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 881 3126 (by decide +kernel)) (Block.ok.part holds16_21 0 2716 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_18 3094 913) (Block.add data16_19 (Block.part data16_20 0 881)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 3094 913 (by decide +kernel)) (Block.ok.add holds16_19 (Block.ok.part holds16_20 0 881 (by decide +kernel))))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_17 1454 2553) (Block.part data16_18 0 3094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 1454 2553 (by decide +kernel)) (Block.ok.part holds16_18 0 3094 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_15 3707 301) (Block.add data16_16 (Block.part data16_17 0 1454)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3707 301 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 1454 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_14 2056 1951) (Block.part data16_15 0 3707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 2056 1951 (by decide +kernel)) (Block.ok.part holds16_15 0 3707 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_13 396 3611) (Block.part data16_14 0 2056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 396 3611 (by decide +kernel)) (Block.ok.part holds16_14 0 2056 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 2662 1345) (Block.add data16_12 (Block.part data16_13 0 396)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 2662 1345 (by decide +kernel)) (Block.ok.add holds16_12 (Block.ok.part holds16_13 0 396 (by decide +kernel))))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_10 934 3074) (Block.part data16_11 0 2662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 934 3074 (by decide +kernel)) (Block.ok.part holds16_11 0 2662 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 3140 867) (Block.add data16_9 (Block.part data16_10 0 934)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 3140 867 (by decide +kernel)) (Block.ok.add holds16_9 (Block.ok.part holds16_10 0 934 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_7 1223 2784) (Block.part data16_8 0 3140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 1223 2784 (by decide +kernel)) (Block.ok.part holds16_8 0 3140 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 3346 662) (Block.add data16_6 (Block.part data16_7 0 1223)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3346 662 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 1223 (by decide +kernel))))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 1525 2482) (Block.part data16_5 0 3346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1525 2482 (by decide +kernel)) (Block.ok.part holds16_5 0 3346 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 3727 280) (Block.add data16_3 (Block.part data16_4 0 1525)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3727 280 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 1525 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1923 2084) (Block.part data16_2 0 3727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1923 2084 (by decide +kernel)) (Block.ok.part holds16_2 0 3727 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1923 (by decide +kernel)))

theorem holds14_25 : Block.ok 16 data14_25 :=
  Block.pass (b := (Block.add (Block.part data15_37 2208 1737) data15_38)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_37 2208 1737 (by decide +kernel)) holds15_38)

theorem holds14_24 : Block.ok 16 data14_24 :=
  Block.pass (b := (Block.add (Block.part data15_36 377 3568) (Block.part data15_37 0 2208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_36 377 3568 (by decide +kernel)) (Block.ok.part holds15_37 0 2208 (by decide +kernel)))

theorem holds14_23 : Block.ok 16 data14_23 :=
  Block.pass (b := (Block.add (Block.part data15_34 2549 1396) (Block.add data15_35 (Block.part data15_36 0 377)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_34 2549 1396 (by decide +kernel)) (Block.ok.add holds15_35 (Block.ok.part holds15_36 0 377 (by decide +kernel))))

theorem holds14_22 : Block.ok 16 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_33 732 3212) (Block.part data15_34 0 2549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_33 732 3212 (by decide +kernel)) (Block.ok.part holds15_34 0 2549 (by decide +kernel)))

theorem holds14_21 : Block.ok 16 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_31 2873 1072) (Block.add data15_32 (Block.part data15_33 0 732)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_31 2873 1072 (by decide +kernel)) (Block.ok.add holds15_32 (Block.ok.part holds15_33 0 732 (by decide +kernel))))

theorem holds14_20 : Block.ok 16 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_30 943 3002) (Block.part data15_31 0 2873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_30 943 3002 (by decide +kernel)) (Block.ok.part holds15_31 0 2873 (by decide +kernel)))

theorem holds14_19 : Block.ok 16 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_28 2925 1020) (Block.add data15_29 (Block.part data15_30 0 943)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_28 2925 1020 (by decide +kernel)) (Block.ok.add holds15_29 (Block.ok.part holds15_30 0 943 (by decide +kernel))))

theorem holds14_18 : Block.ok 16 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_27 1087 2857) (Block.part data15_28 0 2925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_27 1087 2857 (by decide +kernel)) (Block.ok.part holds15_28 0 2925 (by decide +kernel)))

theorem holds14_17 : Block.ok 16 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_25 3027 918) (Block.add data15_26 (Block.part data15_27 0 1087)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 3027 918 (by decide +kernel)) (Block.ok.add holds15_26 (Block.ok.part holds15_27 0 1087 (by decide +kernel))))
