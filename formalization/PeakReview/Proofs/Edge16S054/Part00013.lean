module

public import PeakReview.Proofs.Edge16S054.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,871 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S054
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds26_26 : Block.ok 16 data26_26 :=
  Block.pass (b := (Block.add (Block.part data27_28 1154 2871) (Block.part data27_29 0 1420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_28 1154 2871 (by decide +kernel)) (Block.ok.part holds27_29 0 1420 (by decide +kernel)))

theorem holds26_25 : Block.ok 16 data26_25 :=
  Block.pass (b := (Block.add (Block.part data27_27 878 3146) (Block.part data27_28 0 1154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_27 878 3146 (by decide +kernel)) (Block.ok.part holds27_28 0 1154 (by decide +kernel)))

theorem holds26_24 : Block.ok 16 data26_24 :=
  Block.pass (b := (Block.add (Block.part data27_26 632 3393) (Block.part data27_27 0 878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_26 632 3393 (by decide +kernel)) (Block.ok.part holds27_27 0 878 (by decide +kernel)))

theorem holds26_23 : Block.ok 16 data26_23 :=
  Block.pass (b := (Block.add (Block.part data27_25 348 3677) (Block.part data27_26 0 632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_25 348 3677 (by decide +kernel)) (Block.ok.part holds27_26 0 632 (by decide +kernel)))

theorem holds26_22 : Block.ok 16 data26_22 :=
  Block.pass (b := (Block.add (Block.part data27_24 81 3943) (Block.part data27_25 0 348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_24 81 3943 (by decide +kernel)) (Block.ok.part holds27_25 0 348 (by decide +kernel)))

theorem holds26_21 : Block.ok 16 data26_21 :=
  Block.pass (b := (Block.add (Block.part data27_22 3902 123) (Block.add data27_23 (Block.part data27_24 0 81)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_22 3902 123 (by decide +kernel)) (Block.ok.add holds27_23 (Block.ok.part holds27_24 0 81 (by decide +kernel))))

theorem holds26_20 : Block.ok 16 data26_20 :=
  Block.pass (b := (Block.add (Block.part data27_21 3637 387) (Block.part data27_22 0 3902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_21 3637 387 (by decide +kernel)) (Block.ok.part holds27_22 0 3902 (by decide +kernel)))

theorem holds26_19 : Block.ok 16 data26_19 :=
  Block.pass (b := (Block.add (Block.part data27_20 3269 756) (Block.part data27_21 0 3637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_20 3269 756 (by decide +kernel)) (Block.ok.part holds27_21 0 3637 (by decide +kernel)))

theorem holds26_18 : Block.ok 16 data26_18 :=
  Block.pass (b := (Block.add (Block.part data27_19 2911 1114) (Block.part data27_20 0 3269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_19 2911 1114 (by decide +kernel)) (Block.ok.part holds27_20 0 3269 (by decide +kernel)))

theorem holds26_17 : Block.ok 16 data26_17 :=
  Block.pass (b := (Block.add (Block.part data27_18 2725 1299) (Block.part data27_19 0 2911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_18 2725 1299 (by decide +kernel)) (Block.ok.part holds27_19 0 2911 (by decide +kernel)))

theorem holds26_16 : Block.ok 16 data26_16 :=
  Block.pass (b := (Block.add (Block.part data27_17 2904 1121) (Block.part data27_18 0 2725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_17 2904 1121 (by decide +kernel)) (Block.ok.part holds27_18 0 2725 (by decide +kernel)))

theorem holds26_15 : Block.ok 16 data26_15 :=
  Block.pass (b := (Block.add (Block.part data27_16 3234 791) (Block.part data27_17 0 2904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_16 3234 791 (by decide +kernel)) (Block.ok.part holds27_17 0 2904 (by decide +kernel)))

theorem holds26_14 : Block.ok 16 data26_14 :=
  Block.pass (b := (Block.add (Block.part data27_15 3175 849) (Block.part data27_16 0 3234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_15 3175 849 (by decide +kernel)) (Block.ok.part holds27_16 0 3234 (by decide +kernel)))

theorem holds26_13 : Block.ok 16 data26_13 :=
  Block.pass (b := (Block.add (Block.part data27_14 2792 1233) (Block.part data27_15 0 3175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_14 2792 1233 (by decide +kernel)) (Block.ok.part holds27_15 0 3175 (by decide +kernel)))

theorem holds26_12 : Block.ok 16 data26_12 :=
  Block.pass (b := (Block.add (Block.part data27_13 2364 1661) (Block.part data27_14 0 2792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_13 2364 1661 (by decide +kernel)) (Block.ok.part holds27_14 0 2792 (by decide +kernel)))

theorem holds26_11 : Block.ok 16 data26_11 :=
  Block.pass (b := (Block.add (Block.part data27_12 1900 2124) (Block.part data27_13 0 2364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_12 1900 2124 (by decide +kernel)) (Block.ok.part holds27_13 0 2364 (by decide +kernel)))

theorem holds26_10 : Block.ok 16 data26_10 :=
  Block.pass (b := (Block.add (Block.part data27_11 1320 2705) (Block.part data27_12 0 1900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_11 1320 2705 (by decide +kernel)) (Block.ok.part holds27_12 0 1900 (by decide +kernel)))

theorem holds26_9 : Block.ok 16 data26_9 :=
  Block.pass (b := (Block.add (Block.part data27_10 657 3368) (Block.part data27_11 0 1320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_10 657 3368 (by decide +kernel)) (Block.ok.part holds27_11 0 1320 (by decide +kernel)))

theorem holds26_8 : Block.ok 16 data26_8 :=
  Block.pass (b := (Block.add (Block.part data27_8 3853 172) (Block.add data27_9 (Block.part data27_10 0 657)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_8 3853 172 (by decide +kernel)) (Block.ok.add holds27_9 (Block.ok.part holds27_10 0 657 (by decide +kernel))))

theorem holds26_7 : Block.ok 16 data26_7 :=
  Block.pass (b := (Block.add (Block.part data27_7 2874 1151) (Block.part data27_8 0 3853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_7 2874 1151 (by decide +kernel)) (Block.ok.part holds27_8 0 3853 (by decide +kernel)))

theorem holds26_6 : Block.ok 16 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_6 1823 2201) (Block.part data27_7 0 2874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_6 1823 2201 (by decide +kernel)) (Block.ok.part holds27_7 0 2874 (by decide +kernel)))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_5 495 3530) (Block.part data27_6 0 1823))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 495 3530 (by decide +kernel)) (Block.ok.part holds27_6 0 1823 (by decide +kernel)))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_3 3555 469) (Block.add data27_4 (Block.part data27_5 0 495)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 3555 469 (by decide +kernel)) (Block.ok.add holds27_4 (Block.ok.part holds27_5 0 495 (by decide +kernel))))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_2 2525 1500) (Block.part data27_3 0 3555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 2525 1500 (by decide +kernel)) (Block.ok.part holds27_3 0 3555 (by decide +kernel)))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_1 1905 2120) (Block.part data27_2 0 2525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 1905 2120 (by decide +kernel)) (Block.ok.part holds27_2 0 2525 (by decide +kernel)))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 2330 1694) (Block.part data27_1 0 1905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 2330 1694 (by decide +kernel)) (Block.ok.part holds27_1 0 1905 (by decide +kernel)))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 2330)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 2330 (by decide +kernel))

theorem holds25_30 : Block.ok 16 data25_30 :=
  Block.pass (b := (Block.add (Block.part data26_31 3953 35) data26_32)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_31 3953 35 (by decide +kernel)) holds26_32)

theorem holds25_29 : Block.ok 16 data25_29 :=
  Block.pass (b := (Block.add (Block.part data26_30 3348 641) (Block.part data26_31 0 3953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_30 3348 641 (by decide +kernel)) (Block.ok.part holds26_31 0 3953 (by decide +kernel)))

theorem holds25_28 : Block.ok 16 data25_28 :=
  Block.pass (b := (Block.add (Block.part data26_29 2848 1140) (Block.part data26_30 0 3348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_29 2848 1140 (by decide +kernel)) (Block.ok.part holds26_30 0 3348 (by decide +kernel)))

theorem holds25_27 : Block.ok 16 data25_27 :=
  Block.pass (b := (Block.add (Block.part data26_28 2441 1548) (Block.part data26_29 0 2848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_28 2441 1548 (by decide +kernel)) (Block.ok.part holds26_29 0 2848 (by decide +kernel)))

theorem holds25_26 : Block.ok 16 data25_26 :=
  Block.pass (b := (Block.add (Block.part data26_27 2127 1861) (Block.part data26_28 0 2441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_27 2127 1861 (by decide +kernel)) (Block.ok.part holds26_28 0 2441 (by decide +kernel)))

theorem holds25_25 : Block.ok 16 data25_25 :=
  Block.pass (b := (Block.add (Block.part data26_26 2084 1905) (Block.part data26_27 0 2127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_26 2084 1905 (by decide +kernel)) (Block.ok.part holds26_27 0 2127 (by decide +kernel)))

theorem holds25_24 : Block.ok 16 data25_24 :=
  Block.pass (b := (Block.add (Block.part data26_25 1927 2061) (Block.part data26_26 0 2084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_25 1927 2061 (by decide +kernel)) (Block.ok.part holds26_26 0 2084 (by decide +kernel)))

theorem holds25_23 : Block.ok 16 data25_23 :=
  Block.pass (b := (Block.add (Block.part data26_24 1956 2033) (Block.part data26_25 0 1927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_24 1956 2033 (by decide +kernel)) (Block.ok.part holds26_25 0 1927 (by decide +kernel)))

theorem holds25_22 : Block.ok 16 data25_22 :=
  Block.pass (b := (Block.add (Block.part data26_23 1809 2179) (Block.part data26_24 0 1956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_23 1809 2179 (by decide +kernel)) (Block.ok.part holds26_24 0 1956 (by decide +kernel)))

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.add (Block.part data26_22 1589 2400) (Block.part data26_23 0 1809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_22 1589 2400 (by decide +kernel)) (Block.ok.part holds26_23 0 1809 (by decide +kernel)))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.add (Block.part data26_21 1361 2627) (Block.part data26_22 0 1589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_21 1361 2627 (by decide +kernel)) (Block.ok.part holds26_22 0 1589 (by decide +kernel)))

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part data26_20 1248 2741) (Block.part data26_21 0 1361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_20 1248 2741 (by decide +kernel)) (Block.ok.part holds26_21 0 1361 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.add (Block.part data26_19 1249 2739) (Block.part data26_20 0 1248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_19 1249 2739 (by decide +kernel)) (Block.ok.part holds26_20 0 1248 (by decide +kernel)))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.add (Block.part data26_18 1186 2803) (Block.part data26_19 0 1249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_18 1186 2803 (by decide +kernel)) (Block.ok.part holds26_19 0 1249 (by decide +kernel)))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.add (Block.part data26_17 1061 2927) (Block.part data26_18 0 1186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_17 1061 2927 (by decide +kernel)) (Block.ok.part holds26_18 0 1186 (by decide +kernel)))
