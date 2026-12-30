module

public import PeakReview.Proofs.Edge16S081.Part00034

/-! Terminal root 16. The kernel checks every transition on 166,987 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_36 1924 2057) (Block.part data23_37 0 1960))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_36 1924 2057 (by decide +kernel)) (Block.ok.part holds23_37 0 1960 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part data23_35 1836 2145) (Block.part data23_36 0 1924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_35 1836 2145 (by decide +kernel)) (Block.ok.part holds23_36 0 1924 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_34 1609 2372) (Block.part data23_35 0 1836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_34 1609 2372 (by decide +kernel)) (Block.ok.part holds23_35 0 1836 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_33 1197 2784) (Block.part data23_34 0 1609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_33 1197 2784 (by decide +kernel)) (Block.ok.part holds23_34 0 1609 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_32 952 3029) (Block.part data23_33 0 1197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_32 952 3029 (by decide +kernel)) (Block.ok.part holds23_33 0 1197 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_31 630 3352) (Block.part data23_32 0 952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 630 3352 (by decide +kernel)) (Block.ok.part holds23_32 0 952 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_30 276 3705) (Block.part data23_31 0 630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 276 3705 (by decide +kernel)) (Block.ok.part holds23_31 0 630 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_28 3846 135) (Block.add data23_29 (Block.part data23_30 0 276)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_28 3846 135 (by decide +kernel)) (Block.ok.add holds23_29 (Block.ok.part holds23_30 0 276 (by decide +kernel))))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_27 3433 548) (Block.part data23_28 0 3846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 3433 548 (by decide +kernel)) (Block.ok.part holds23_28 0 3846 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_26 2925 1056) (Block.part data23_27 0 3433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 2925 1056 (by decide +kernel)) (Block.ok.part holds23_27 0 3433 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_25 2556 1425) (Block.part data23_26 0 2925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 2556 1425 (by decide +kernel)) (Block.ok.part holds23_26 0 2925 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_24 2288 1694) (Block.part data23_25 0 2556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 2288 1694 (by decide +kernel)) (Block.ok.part holds23_25 0 2556 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_23 1978 2003) (Block.part data23_24 0 2288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 1978 2003 (by decide +kernel)) (Block.ok.part holds23_24 0 2288 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_22 1695 2286) (Block.part data23_23 0 1978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 1695 2286 (by decide +kernel)) (Block.ok.part holds23_23 0 1978 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_21 1322 2659) (Block.part data23_22 0 1695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 1322 2659 (by decide +kernel)) (Block.ok.part holds23_22 0 1695 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_20 894 3087) (Block.part data23_21 0 1322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 894 3087 (by decide +kernel)) (Block.ok.part holds23_21 0 1322 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_19 553 3428) (Block.part data23_20 0 894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 553 3428 (by decide +kernel)) (Block.ok.part holds23_20 0 894 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_18 186 3796) (Block.part data23_19 0 553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 186 3796 (by decide +kernel)) (Block.ok.part holds23_19 0 553 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_16 3721 260) (Block.add data23_17 (Block.part data23_18 0 186)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 3721 260 (by decide +kernel)) (Block.ok.add holds23_17 (Block.ok.part holds23_18 0 186 (by decide +kernel))))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_15 3327 654) (Block.part data23_16 0 3721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 3327 654 (by decide +kernel)) (Block.ok.part holds23_16 0 3721 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_14 3041 940) (Block.part data23_15 0 3327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 3041 940 (by decide +kernel)) (Block.ok.part holds23_15 0 3327 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_13 2742 1239) (Block.part data23_14 0 3041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 2742 1239 (by decide +kernel)) (Block.ok.part holds23_14 0 3041 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_12 2436 1546) (Block.part data23_13 0 2742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 2436 1546 (by decide +kernel)) (Block.ok.part holds23_13 0 2742 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_11 1937 2044) (Block.part data23_12 0 2436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 1937 2044 (by decide +kernel)) (Block.ok.part holds23_12 0 2436 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_10 1555 2426) (Block.part data23_11 0 1937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 1555 2426 (by decide +kernel)) (Block.ok.part holds23_11 0 1937 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_9 1251 2730) (Block.part data23_10 0 1555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 1251 2730 (by decide +kernel)) (Block.ok.part holds23_10 0 1555 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_8 1024 2957) (Block.part data23_9 0 1251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 1024 2957 (by decide +kernel)) (Block.ok.part holds23_9 0 1251 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_7 741 3240) (Block.part data23_8 0 1024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 741 3240 (by decide +kernel)) (Block.ok.part holds23_8 0 1024 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_6 305 3677) (Block.part data23_7 0 741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 305 3677 (by decide +kernel)) (Block.ok.part holds23_7 0 741 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 3783 198) (Block.add data23_5 (Block.part data23_6 0 305)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3783 198 (by decide +kernel)) (Block.ok.add holds23_5 (Block.ok.part holds23_6 0 305 (by decide +kernel))))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 3387 594) (Block.part data23_4 0 3783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 3387 594 (by decide +kernel)) (Block.ok.part holds23_4 0 3783 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 3332 649) (Block.part data23_3 0 3387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3332 649 (by decide +kernel)) (Block.ok.part holds23_3 0 3387 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 3463 518) (Block.part data23_2 0 3332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3463 518 (by decide +kernel)) (Block.ok.part holds23_2 0 3332 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3718 263) (Block.part data23_1 0 3463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3718 263 (by decide +kernel)) (Block.ok.part holds23_1 0 3463 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3718)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3718 (by decide +kernel))

theorem holds21_54 : Block.ok 16 data21_54 :=
  Block.pass (b := (Block.part data22_52 940 3034)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_52 940 3034 (by decide +kernel))

theorem holds21_53 : Block.ok 16 data21_53 :=
  Block.pass (b := (Block.add (Block.part data22_51 1630 2344) (Block.part data22_52 0 940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_51 1630 2344 (by decide +kernel)) (Block.ok.part holds22_52 0 940 (by decide +kernel)))

theorem holds21_52 : Block.ok 16 data21_52 :=
  Block.pass (b := (Block.add (Block.part data22_50 2120 1853) (Block.part data22_51 0 1630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_50 2120 1853 (by decide +kernel)) (Block.ok.part holds22_51 0 1630 (by decide +kernel)))

theorem holds21_51 : Block.ok 16 data21_51 :=
  Block.pass (b := (Block.add (Block.part data22_49 2583 1391) (Block.part data22_50 0 2120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_49 2583 1391 (by decide +kernel)) (Block.ok.part holds22_50 0 2120 (by decide +kernel)))

theorem holds21_50 : Block.ok 16 data21_50 :=
  Block.pass (b := (Block.add (Block.part data22_48 2902 1071) (Block.part data22_49 0 2583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_48 2902 1071 (by decide +kernel)) (Block.ok.part holds22_49 0 2583 (by decide +kernel)))

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.add (Block.part data22_47 3200 774) (Block.part data22_48 0 2902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_47 3200 774 (by decide +kernel)) (Block.ok.part holds22_48 0 2902 (by decide +kernel)))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.add (Block.part data22_46 3458 516) (Block.part data22_47 0 3200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_46 3458 516 (by decide +kernel)) (Block.ok.part holds22_47 0 3200 (by decide +kernel)))
