module

public import PeakReview.Proofs.Edge20S000.Part00013

/-! Terminal root 20. The kernel checks every transition on 165,064 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_5 2215 1720) (Block.part data19_6 0 1666))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 2215 1720 (by decide +kernel)) (Block.ok.part holds19_6 0 1666 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_4 2986 948) (Block.part data19_5 0 2215))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 2986 948 (by decide +kernel)) (Block.ok.part holds19_5 0 2215 (by decide +kernel)))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.part data19_4 307 2679)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_4 307 2679 (by decide +kernel))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_3 1523 2412) (Block.part data19_4 0 307))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1523 2412 (by decide +kernel)) (Block.ok.part holds19_4 0 307 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_2 2654 1280) (Block.part data19_3 0 1523))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2654 1280 (by decide +kernel)) (Block.ok.part holds19_3 0 1523 (by decide +kernel)))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_1 3776 159) (Block.part data19_2 0 2654))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3776 159 (by decide +kernel)) (Block.ok.part holds19_2 0 2654 (by decide +kernel)))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.part data19_1 925 2851)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_1 925 2851 (by decide +kernel))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2302 1632) (Block.part data19_1 0 925))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2302 1632 (by decide +kernel)) (Block.ok.part holds19_1 0 925 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2302)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2302 (by decide +kernel))

theorem holds17_30 : Block.ok 20 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_25 3955 20) data18_26)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 3955 20 (by decide +kernel)) holds18_26)

theorem holds17_29 : Block.ok 20 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_24 3968 7) (Block.part data18_25 0 3955))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 3968 7 (by decide +kernel)) (Block.ok.part holds18_25 0 3955 (by decide +kernel)))

theorem holds17_28 : Block.ok 20 data17_28 :=
  Block.pass (b := (Block.part data18_24 206 3762)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_24 206 3762 (by decide +kernel))

theorem holds17_27 : Block.ok 20 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_23 407 3568) (Block.part data18_24 0 206))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 407 3568 (by decide +kernel)) (Block.ok.part holds18_24 0 206 (by decide +kernel)))

theorem holds17_26 : Block.ok 20 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_22 411 3564) (Block.part data18_23 0 407))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 411 3564 (by decide +kernel)) (Block.ok.part holds18_23 0 407 (by decide +kernel)))

theorem holds17_25 : Block.ok 20 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_21 326 3650) (Block.part data18_22 0 411))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 326 3650 (by decide +kernel)) (Block.ok.part holds18_22 0 411 (by decide +kernel)))

theorem holds17_24 : Block.ok 20 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_20 330 3645) (Block.part data18_21 0 326))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 330 3645 (by decide +kernel)) (Block.ok.part holds18_21 0 326 (by decide +kernel)))

theorem holds17_23 : Block.ok 20 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_19 208 3767) (Block.part data18_20 0 330))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 208 3767 (by decide +kernel)) (Block.ok.part holds18_20 0 330 (by decide +kernel)))

theorem holds17_22 : Block.ok 20 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_18 262 3713) (Block.part data18_19 0 208))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 262 3713 (by decide +kernel)) (Block.ok.part holds18_19 0 208 (by decide +kernel)))

theorem holds17_21 : Block.ok 20 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_17 495 3480) (Block.part data18_18 0 262))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 495 3480 (by decide +kernel)) (Block.ok.part holds18_18 0 262 (by decide +kernel)))

theorem holds17_20 : Block.ok 20 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_16 932 3044) (Block.part data18_17 0 495))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 932 3044 (by decide +kernel)) (Block.ok.part holds18_17 0 495 (by decide +kernel)))

theorem holds17_19 : Block.ok 20 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_15 1444 2531) (Block.part data18_16 0 932))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 1444 2531 (by decide +kernel)) (Block.ok.part holds18_16 0 932 (by decide +kernel)))

theorem holds17_18 : Block.ok 20 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_14 1675 2300) (Block.part data18_15 0 1444))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 1675 2300 (by decide +kernel)) (Block.ok.part holds18_15 0 1444 (by decide +kernel)))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_13 1900 2075) (Block.part data18_14 0 1675))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 1900 2075 (by decide +kernel)) (Block.ok.part holds18_14 0 1675 (by decide +kernel)))

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_12 1964 2011) (Block.part data18_13 0 1900))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 1964 2011 (by decide +kernel)) (Block.ok.part holds18_13 0 1900 (by decide +kernel)))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_11 2190 1785) (Block.part data18_12 0 1964))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 2190 1785 (by decide +kernel)) (Block.ok.part holds18_12 0 1964 (by decide +kernel)))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_10 2676 1300) (Block.part data18_11 0 2190))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 2676 1300 (by decide +kernel)) (Block.ok.part holds18_11 0 2190 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_9 3342 633) (Block.part data18_10 0 2676))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3342 633 (by decide +kernel)) (Block.ok.part holds18_10 0 2676 (by decide +kernel)))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.part data18_9 263 3079)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_9 263 3079 (by decide +kernel))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_8 845 3130) (Block.part data18_9 0 263))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 845 3130 (by decide +kernel)) (Block.ok.part holds18_9 0 263 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_7 1324 2651) (Block.part data18_8 0 845))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1324 2651 (by decide +kernel)) (Block.ok.part holds18_8 0 845 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_6 2095 1880) (Block.part data18_7 0 1324))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 2095 1880 (by decide +kernel)) (Block.ok.part holds18_7 0 1324 (by decide +kernel)))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_5 3051 925) (Block.part data18_6 0 2095))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 3051 925 (by decide +kernel)) (Block.ok.part holds18_6 0 2095 (by decide +kernel)))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.part data18_5 43 3008)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_5 43 3008 (by decide +kernel))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_4 970 3005) (Block.part data18_5 0 43))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 970 3005 (by decide +kernel)) (Block.ok.part holds18_5 0 43 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_3 1937 2038) (Block.part data18_4 0 970))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 1937 2038 (by decide +kernel)) (Block.ok.part holds18_4 0 970 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_2 2884 1091) (Block.part data18_3 0 1937))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2884 1091 (by decide +kernel)) (Block.ok.part holds18_3 0 1937 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_1 3949 26) (Block.part data18_2 0 2884))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 3949 26 (by decide +kernel)) (Block.ok.part holds18_2 0 2884 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.part data18_1 1279 2670)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_1 1279 2670 (by decide +kernel))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 2424 1551) (Block.part data18_1 0 1279))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 2424 1551 (by decide +kernel)) (Block.ok.part holds18_1 0 1279 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 2424)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 2424 (by decide +kernel))

theorem holds16_30 : Block.ok 20 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_29 3265 647) data17_30)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 3265 647 (by decide +kernel)) holds17_30)

theorem holds16_29 : Block.ok 20 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_28 2809 1104) (Block.part data17_29 0 3265))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 2809 1104 (by decide +kernel)) (Block.ok.part holds17_29 0 3265 (by decide +kernel)))
