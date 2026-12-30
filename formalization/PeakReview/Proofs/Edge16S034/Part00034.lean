module

public import PeakReview.Proofs.Edge16S034.Part00027

/-! Terminal root 16. The kernel checks every transition on 167,260 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S034
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_19 890 3128) (Block.part data24_20 0 1152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 890 3128 (by decide +kernel)) (Block.ok.part holds24_20 0 1152 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_18 554 3463) (Block.part data24_19 0 890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 554 3463 (by decide +kernel)) (Block.ok.part holds24_19 0 890 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_17 212 3805) (Block.part data24_18 0 554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 212 3805 (by decide +kernel)) (Block.ok.part holds24_18 0 554 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_15 3863 154) (Block.add data24_16 (Block.part data24_17 0 212)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 3863 154 (by decide +kernel)) (Block.ok.add holds24_16 (Block.ok.part holds24_17 0 212 (by decide +kernel))))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_14 3642 375) (Block.part data24_15 0 3863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 3642 375 (by decide +kernel)) (Block.ok.part holds24_15 0 3863 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_13 3326 692) (Block.part data24_14 0 3642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 3326 692 (by decide +kernel)) (Block.ok.part holds24_14 0 3642 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_12 3054 963) (Block.part data24_13 0 3326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 3054 963 (by decide +kernel)) (Block.ok.part holds24_13 0 3326 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_11 2738 1279) (Block.part data24_12 0 3054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 2738 1279 (by decide +kernel)) (Block.ok.part holds24_12 0 3054 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_10 2337 1680) (Block.part data24_11 0 2738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 2337 1680 (by decide +kernel)) (Block.ok.part holds24_11 0 2738 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_9 1777 2240) (Block.part data24_10 0 2337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 1777 2240 (by decide +kernel)) (Block.ok.part holds24_10 0 2337 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_8 1262 2755) (Block.part data24_9 0 1777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 1262 2755 (by decide +kernel)) (Block.ok.part holds24_9 0 1777 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_7 957 3060) (Block.part data24_8 0 1262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 957 3060 (by decide +kernel)) (Block.ok.part holds24_8 0 1262 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_6 651 3367) (Block.part data24_7 0 957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 651 3367 (by decide +kernel)) (Block.ok.part holds24_7 0 957 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_5 322 3695) (Block.part data24_6 0 651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 322 3695 (by decide +kernel)) (Block.ok.part holds24_6 0 651 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 3919 98) (Block.add data24_4 (Block.part data24_5 0 322)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 3919 98 (by decide +kernel)) (Block.ok.add holds24_4 (Block.ok.part holds24_5 0 322 (by decide +kernel))))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 3681 336) (Block.part data24_3 0 3919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 3681 336 (by decide +kernel)) (Block.ok.part holds24_3 0 3919 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 3605 412) (Block.part data24_2 0 3681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 3605 412 (by decide +kernel)) (Block.ok.part holds24_2 0 3681 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 3786 231) (Block.part data24_1 0 3605))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3786 231 (by decide +kernel)) (Block.ok.part holds24_1 0 3605 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 3786)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 3786 (by decide +kernel))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.part data23_38 754 3175)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_38 754 3175 (by decide +kernel))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part data23_37 1258 2671) (Block.part data23_38 0 754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_37 1258 2671 (by decide +kernel)) (Block.ok.part holds23_38 0 754 (by decide +kernel)))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part data23_36 1490 2439) (Block.part data23_37 0 1258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_36 1490 2439 (by decide +kernel)) (Block.ok.part holds23_37 0 1258 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part data23_35 1919 2010) (Block.part data23_36 0 1490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_35 1919 2010 (by decide +kernel)) (Block.ok.part holds23_36 0 1490 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part data23_34 2093 1836) (Block.part data23_35 0 1919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_34 2093 1836 (by decide +kernel)) (Block.ok.part holds23_35 0 1919 (by decide +kernel)))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_33 2210 1719) (Block.part data23_34 0 2093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_33 2210 1719 (by decide +kernel)) (Block.ok.part holds23_34 0 2093 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part data23_32 2450 1479) (Block.part data23_33 0 2210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_32 2450 1479 (by decide +kernel)) (Block.ok.part holds23_33 0 2210 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_31 2697 1232) (Block.part data23_32 0 2450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 2697 1232 (by decide +kernel)) (Block.ok.part holds23_32 0 2450 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_30 2867 1062) (Block.part data23_31 0 2697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 2867 1062 (by decide +kernel)) (Block.ok.part holds23_31 0 2697 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_29 3081 848) (Block.part data23_30 0 2867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 3081 848 (by decide +kernel)) (Block.ok.part holds23_30 0 2867 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_28 3313 616) (Block.part data23_29 0 3081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_28 3313 616 (by decide +kernel)) (Block.ok.part holds23_29 0 3081 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_27 3365 564) (Block.part data23_28 0 3313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 3365 564 (by decide +kernel)) (Block.ok.part holds23_28 0 3313 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_26 3250 679) (Block.part data23_27 0 3365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 3250 679 (by decide +kernel)) (Block.ok.part holds23_27 0 3365 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_25 3102 827) (Block.part data23_26 0 3250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 3102 827 (by decide +kernel)) (Block.ok.part holds23_26 0 3250 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_24 2792 1137) (Block.part data23_25 0 3102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 2792 1137 (by decide +kernel)) (Block.ok.part holds23_25 0 3102 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_23 2660 1269) (Block.part data23_24 0 2792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 2660 1269 (by decide +kernel)) (Block.ok.part holds23_24 0 2792 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_22 2541 1388) (Block.part data23_23 0 2660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 2541 1388 (by decide +kernel)) (Block.ok.part holds23_23 0 2660 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_21 2546 1383) (Block.part data23_22 0 2541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 2546 1383 (by decide +kernel)) (Block.ok.part holds23_22 0 2541 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_20 2461 1468) (Block.part data23_21 0 2546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 2461 1468 (by decide +kernel)) (Block.ok.part holds23_21 0 2546 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_19 2286 1643) (Block.part data23_20 0 2461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 2286 1643 (by decide +kernel)) (Block.ok.part holds23_20 0 2461 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_18 2187 1742) (Block.part data23_19 0 2286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 2187 1742 (by decide +kernel)) (Block.ok.part holds23_19 0 2286 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_17 2217 1712) (Block.part data23_18 0 2187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 2217 1712 (by decide +kernel)) (Block.ok.part holds23_18 0 2187 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_16 2371 1558) (Block.part data23_17 0 2217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 2371 1558 (by decide +kernel)) (Block.ok.part holds23_17 0 2217 (by decide +kernel)))
