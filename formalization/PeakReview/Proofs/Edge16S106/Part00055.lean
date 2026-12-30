module

public import PeakReview.Proofs.Edge16S106.Part00048

/-! Terminal root 16. The kernel checks every transition on 168,890 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part data22_43 445 3567) (Block.part data22_44 0 870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_43 445 3567 (by decide +kernel)) (Block.ok.part holds22_44 0 870 (by decide +kernel)))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_42 271 3742) (Block.part data22_43 0 445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_42 271 3742 (by decide +kernel)) (Block.ok.part holds22_43 0 445 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_41 286 3726) (Block.part data22_42 0 271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_41 286 3726 (by decide +kernel)) (Block.ok.part holds22_42 0 271 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_40 217 3795) (Block.part data22_41 0 286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_40 217 3795 (by decide +kernel)) (Block.ok.part holds22_41 0 286 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_39 119 3894) (Block.part data22_40 0 217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_39 119 3894 (by decide +kernel)) (Block.ok.part holds22_40 0 217 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_37 3960 53) (Block.add data22_38 (Block.part data22_39 0 119)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 3960 53 (by decide +kernel)) (Block.ok.add holds22_38 (Block.ok.part holds22_39 0 119 (by decide +kernel))))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_36 3683 329) (Block.part data22_37 0 3960))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 3683 329 (by decide +kernel)) (Block.ok.part holds22_37 0 3960 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_35 3541 472) (Block.part data22_36 0 3683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 3541 472 (by decide +kernel)) (Block.ok.part holds22_36 0 3683 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_34 3087 925) (Block.part data22_35 0 3541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 3087 925 (by decide +kernel)) (Block.ok.part holds22_35 0 3541 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_33 2697 1316) (Block.part data22_34 0 3087))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 2697 1316 (by decide +kernel)) (Block.ok.part holds22_34 0 3087 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_32 2271 1741) (Block.part data22_33 0 2697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 2271 1741 (by decide +kernel)) (Block.ok.part holds22_33 0 2697 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_31 1991 2022) (Block.part data22_32 0 2271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 1991 2022 (by decide +kernel)) (Block.ok.part holds22_32 0 2271 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_30 1628 2384) (Block.part data22_31 0 1991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 1628 2384 (by decide +kernel)) (Block.ok.part holds22_31 0 1991 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_29 1112 2901) (Block.part data22_30 0 1628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 1112 2901 (by decide +kernel)) (Block.ok.part holds22_30 0 1628 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_28 625 3387) (Block.part data22_29 0 1112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 625 3387 (by decide +kernel)) (Block.ok.part holds22_29 0 1112 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_27 182 3831) (Block.part data22_28 0 625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 182 3831 (by decide +kernel)) (Block.ok.part holds22_28 0 625 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_25 3878 135) (Block.add data22_26 (Block.part data22_27 0 182)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 3878 135 (by decide +kernel)) (Block.ok.add holds22_26 (Block.ok.part holds22_27 0 182 (by decide +kernel))))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_24 3636 376) (Block.part data22_25 0 3878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 3636 376 (by decide +kernel)) (Block.ok.part holds22_25 0 3878 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_23 3518 495) (Block.part data22_24 0 3636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 3518 495 (by decide +kernel)) (Block.ok.part holds22_24 0 3636 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_22 3109 903) (Block.part data22_23 0 3518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 3109 903 (by decide +kernel)) (Block.ok.part holds22_23 0 3518 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_21 2624 1389) (Block.part data22_22 0 3109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 2624 1389 (by decide +kernel)) (Block.ok.part holds22_22 0 3109 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_20 2224 1788) (Block.part data22_21 0 2624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 2224 1788 (by decide +kernel)) (Block.ok.part holds22_21 0 2624 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_19 1921 2091) (Block.part data22_20 0 2224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 1921 2091 (by decide +kernel)) (Block.ok.part holds22_20 0 2224 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_18 1993 2020) (Block.part data22_19 0 1921))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 1993 2020 (by decide +kernel)) (Block.ok.part holds22_19 0 1921 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_17 1995 2017) (Block.part data22_18 0 1993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 1995 2017 (by decide +kernel)) (Block.ok.part holds22_18 0 1993 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_16 1916 2097) (Block.part data22_17 0 1995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 1916 2097 (by decide +kernel)) (Block.ok.part holds22_17 0 1995 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_15 1763 2249) (Block.part data22_16 0 1916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 1763 2249 (by decide +kernel)) (Block.ok.part holds22_16 0 1916 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_14 1764 2249) (Block.part data22_15 0 1763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 1764 2249 (by decide +kernel)) (Block.ok.part holds22_15 0 1763 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_13 1783 2229) (Block.part data22_14 0 1764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 1783 2229 (by decide +kernel)) (Block.ok.part holds22_14 0 1764 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_12 1896 2117) (Block.part data22_13 0 1783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 1896 2117 (by decide +kernel)) (Block.ok.part holds22_13 0 1783 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_11 2131 1881) (Block.part data22_12 0 1896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 2131 1881 (by decide +kernel)) (Block.ok.part holds22_12 0 1896 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_10 2401 1612) (Block.part data22_11 0 2131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 2401 1612 (by decide +kernel)) (Block.ok.part holds22_11 0 2131 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_9 2602 1410) (Block.part data22_10 0 2401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 2602 1410 (by decide +kernel)) (Block.ok.part holds22_10 0 2401 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_8 2838 1175) (Block.part data22_9 0 2602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 2838 1175 (by decide +kernel)) (Block.ok.part holds22_9 0 2602 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_7 3458 554) (Block.part data22_8 0 2838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 3458 554 (by decide +kernel)) (Block.ok.part holds22_8 0 2838 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.part data22_7 190 3268)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 190 3268 (by decide +kernel))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 751 3262) (Block.part data22_7 0 190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 751 3262 (by decide +kernel)) (Block.ok.part holds22_7 0 190 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 1239 2773) (Block.part data22_6 0 751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1239 2773 (by decide +kernel)) (Block.ok.part holds22_6 0 751 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 1560 2453) (Block.part data22_5 0 1239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1560 2453 (by decide +kernel)) (Block.ok.part holds22_5 0 1239 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 2018 1994) (Block.part data22_4 0 1560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2018 1994 (by decide +kernel)) (Block.ok.part holds22_4 0 1560 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 2700 1313) (Block.part data22_3 0 2018))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2700 1313 (by decide +kernel)) (Block.ok.part holds22_3 0 2018 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 3232 780) (Block.part data22_2 0 2700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3232 780 (by decide +kernel)) (Block.ok.part holds22_2 0 2700 (by decide +kernel)))
