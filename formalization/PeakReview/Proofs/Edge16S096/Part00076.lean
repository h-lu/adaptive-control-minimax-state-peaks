module

public import PeakReview.Proofs.Edge16S096.Part00069

/-! Terminal root 16. The kernel checks every transition on 163,782 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_21 : Block.ok 16 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_28 10 4005) (Block.part data16_29 0 1357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 10 4005 (by decide +kernel)) (Block.ok.part holds16_29 0 1357 (by decide +kernel)))

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_26 2659 1356) (Block.add data16_27 (Block.part data16_28 0 10)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 2659 1356 (by decide +kernel)) (Block.ok.add holds16_27 (Block.ok.part holds16_28 0 10 (by decide +kernel))))

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_25 1182 2833) (Block.part data16_26 0 2659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 1182 2833 (by decide +kernel)) (Block.ok.part holds16_26 0 2659 (by decide +kernel)))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_23 3819 196) (Block.add data16_24 (Block.part data16_25 0 1182)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 3819 196 (by decide +kernel)) (Block.ok.add holds16_24 (Block.ok.part holds16_25 0 1182 (by decide +kernel))))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_22 2393 1623) (Block.part data16_23 0 3819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 2393 1623 (by decide +kernel)) (Block.ok.part holds16_23 0 3819 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_21 1156 2859) (Block.part data16_22 0 2393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 1156 2859 (by decide +kernel)) (Block.ok.part holds16_22 0 2393 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_19 3760 255) (Block.add data16_20 (Block.part data16_21 0 1156)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 3760 255 (by decide +kernel)) (Block.ok.add holds16_20 (Block.ok.part holds16_21 0 1156 (by decide +kernel))))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_18 2439 1577) (Block.part data16_19 0 3760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2439 1577 (by decide +kernel)) (Block.ok.part holds16_19 0 3760 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_17 1065 2950) (Block.part data16_18 0 2439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 1065 2950 (by decide +kernel)) (Block.ok.part holds16_18 0 2439 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_15 3711 304) (Block.add data16_16 (Block.part data16_17 0 1065)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3711 304 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 1065 (by decide +kernel))))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_14 2175 1840) (Block.part data16_15 0 3711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 2175 1840 (by decide +kernel)) (Block.ok.part holds16_15 0 3711 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 755 3261) (Block.part data16_14 0 2175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 755 3261 (by decide +kernel)) (Block.ok.part holds16_14 0 2175 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_11 3377 638) (Block.add data16_12 (Block.part data16_13 0 755)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 3377 638 (by decide +kernel)) (Block.ok.add holds16_12 (Block.ok.part holds16_13 0 755 (by decide +kernel))))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 1861 2154) (Block.part data16_11 0 3377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 1861 2154 (by decide +kernel)) (Block.ok.part holds16_11 0 3377 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 418 3598) (Block.part data16_10 0 1861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 418 3598 (by decide +kernel)) (Block.ok.part holds16_10 0 1861 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 3048 967) (Block.add data16_8 (Block.part data16_9 0 418)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 3048 967 (by decide +kernel)) (Block.ok.add holds16_8 (Block.ok.part holds16_9 0 418 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 1757 2258) (Block.part data16_7 0 3048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 1757 2258 (by decide +kernel)) (Block.ok.part holds16_7 0 3048 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 488 3527) (Block.part data16_6 0 1757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 488 3527 (by decide +kernel)) (Block.ok.part holds16_6 0 1757 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 3355 660) (Block.add data16_4 (Block.part data16_5 0 488)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 3355 660 (by decide +kernel)) (Block.ok.add holds16_4 (Block.ok.part holds16_5 0 488 (by decide +kernel))))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2160 1855) (Block.part data16_3 0 3355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2160 1855 (by decide +kernel)) (Block.ok.part holds16_3 0 3355 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1025 2990) (Block.part data16_2 0 2160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1025 2990 (by decide +kernel)) (Block.ok.part holds16_2 0 2160 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1025 (by decide +kernel)))

theorem holds14_17 : Block.ok 16 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_22 2923 1008) data15_23)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 2923 1008 (by decide +kernel)) holds15_23)

theorem holds14_16 : Block.ok 16 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_21 1607 2324) (Block.part data15_22 0 2923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 1607 2324 (by decide +kernel)) (Block.ok.part holds15_22 0 2923 (by decide +kernel)))

theorem holds14_15 : Block.ok 16 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_20 252 3679) (Block.part data15_21 0 1607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 252 3679 (by decide +kernel)) (Block.ok.part holds15_21 0 1607 (by decide +kernel)))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_18 2819 1112) (Block.add data15_19 (Block.part data15_20 0 252)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 2819 1112 (by decide +kernel)) (Block.ok.add holds15_19 (Block.ok.part holds15_20 0 252 (by decide +kernel))))

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_17 1431 2500) (Block.part data15_18 0 2819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 1431 2500 (by decide +kernel)) (Block.ok.part holds15_18 0 2819 (by decide +kernel)))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_16 79 3852) (Block.part data15_17 0 1431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 79 3852 (by decide +kernel)) (Block.ok.part holds15_17 0 1431 (by decide +kernel)))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_14 2727 1204) (Block.add data15_15 (Block.part data15_16 0 79)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 2727 1204 (by decide +kernel)) (Block.ok.add holds15_15 (Block.ok.part holds15_16 0 79 (by decide +kernel))))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_13 1347 2584) (Block.part data15_14 0 2727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 1347 2584 (by decide +kernel)) (Block.ok.part holds15_14 0 2727 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_12 89 3842) (Block.part data15_13 0 1347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 89 3842 (by decide +kernel)) (Block.ok.part holds15_13 0 1347 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 2534 1397) (Block.add data15_11 (Block.part data15_12 0 89)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 2534 1397 (by decide +kernel)) (Block.ok.add holds15_11 (Block.ok.part holds15_12 0 89 (by decide +kernel))))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 1082 2849) (Block.part data15_10 0 2534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 1082 2849 (by decide +kernel)) (Block.ok.part holds15_10 0 2534 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 3589 343) (Block.add data15_8 (Block.part data15_9 0 1082)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 3589 343 (by decide +kernel)) (Block.ok.add holds15_8 (Block.ok.part holds15_9 0 1082 (by decide +kernel))))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 2237 1694) (Block.part data15_7 0 3589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 2237 1694 (by decide +kernel)) (Block.ok.part holds15_7 0 3589 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 1014 2917) (Block.part data15_6 0 2237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 1014 2917 (by decide +kernel)) (Block.ok.part holds15_6 0 2237 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 3580 352) (Block.add data15_4 (Block.part data15_5 0 1014)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 3580 352 (by decide +kernel)) (Block.ok.add holds15_4 (Block.ok.part holds15_5 0 1014 (by decide +kernel))))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2391 1540) (Block.part data15_3 0 3580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2391 1540 (by decide +kernel)) (Block.ok.part holds15_3 0 3580 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1122 2809) (Block.part data15_2 0 2391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1122 2809 (by decide +kernel)) (Block.ok.part holds15_2 0 2391 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1122 (by decide +kernel)))

theorem holds13_13 : Block.ok 16 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_16 3227 627) data14_17)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 3227 627 (by decide +kernel)) holds14_17)

theorem holds13_12 : Block.ok 16 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_15 2459 1395) (Block.part data14_16 0 3227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 2459 1395 (by decide +kernel)) (Block.ok.part holds14_16 0 3227 (by decide +kernel)))
