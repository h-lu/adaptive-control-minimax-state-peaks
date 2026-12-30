module

public import PeakReview.Proofs.Press18.Part00037

/-! Terminal root 18. The kernel checks every transition on 168,644 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press18
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds27_12 : Block.ok 18 data27_12 :=
  Block.pass (b := (Block.add (Block.part data28_13 50 4011) (Block.part data28_14 0 799))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_13 50 4011 (by decide +kernel)) (Block.ok.part holds28_14 0 799 (by decide +kernel)))

theorem holds27_11 : Block.ok 18 data27_11 :=
  Block.pass (b := (Block.add (Block.part data28_11 3436 625) (Block.add data28_12 (Block.part data28_13 0 50)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_11 3436 625 (by decide +kernel)) (Block.ok.add holds28_12 (Block.ok.part holds28_13 0 50 (by decide +kernel))))

theorem holds27_10 : Block.ok 18 data27_10 :=
  Block.pass (b := (Block.add (Block.part data28_10 2726 1335) (Block.part data28_11 0 3436))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_10 2726 1335 (by decide +kernel)) (Block.ok.part holds28_11 0 3436 (by decide +kernel)))

theorem holds27_9 : Block.ok 18 data27_9 :=
  Block.pass (b := (Block.add (Block.part data28_9 2136 1925) (Block.part data28_10 0 2726))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_9 2136 1925 (by decide +kernel)) (Block.ok.part holds28_10 0 2726 (by decide +kernel)))

theorem holds27_8 : Block.ok 18 data27_8 :=
  Block.pass (b := (Block.add (Block.part data28_8 1648 2413) (Block.part data28_9 0 2136))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_8 1648 2413 (by decide +kernel)) (Block.ok.part holds28_9 0 2136 (by decide +kernel)))

theorem holds27_7 : Block.ok 18 data27_7 :=
  Block.pass (b := (Block.add (Block.part data28_7 1149 2913) (Block.part data28_8 0 1648))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_7 1149 2913 (by decide +kernel)) (Block.ok.part holds28_8 0 1648 (by decide +kernel)))

theorem holds27_6 : Block.ok 18 data27_6 :=
  Block.pass (b := (Block.add (Block.part data28_6 820 3241) (Block.part data28_7 0 1149))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_6 820 3241 (by decide +kernel)) (Block.ok.part holds28_7 0 1149 (by decide +kernel)))

theorem holds27_5 : Block.ok 18 data27_5 :=
  Block.pass (b := (Block.add (Block.part data28_5 415 3646) (Block.part data28_6 0 820))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_5 415 3646 (by decide +kernel)) (Block.ok.part holds28_6 0 820 (by decide +kernel)))

theorem holds27_4 : Block.ok 18 data27_4 :=
  Block.pass (b := (Block.add (Block.part data28_4 182 3879) (Block.part data28_5 0 415))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_4 182 3879 (by decide +kernel)) (Block.ok.part holds28_5 0 415 (by decide +kernel)))

theorem holds27_3 : Block.ok 18 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_2 4030 31) (Block.add data28_3 (Block.part data28_4 0 182)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 4030 31 (by decide +kernel)) (Block.ok.add holds28_3 (Block.ok.part holds28_4 0 182 (by decide +kernel))))

theorem holds27_2 : Block.ok 18 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_1 3843 218) (Block.part data28_2 0 4030))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 3843 218 (by decide +kernel)) (Block.ok.part holds28_2 0 4030 (by decide +kernel)))

theorem holds27_1 : Block.ok 18 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_0 3784 277) (Block.part data28_1 0 3843))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 3784 277 (by decide +kernel)) (Block.ok.part holds28_1 0 3843 (by decide +kernel)))

theorem holds27_0 : Block.ok 18 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 3784)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 3784 (by decide +kernel))

theorem holds26_21 : Block.ok 18 data26_21 :=
  Block.pass (b := (Block.add (Block.part data27_25 3248 803) data27_26)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_25 3248 803 (by decide +kernel)) holds27_26)

theorem holds26_20 : Block.ok 18 data26_20 :=
  Block.pass (b := (Block.add (Block.part data27_24 2398 1653) (Block.part data27_25 0 3248))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_24 2398 1653 (by decide +kernel)) (Block.ok.part holds27_25 0 3248 (by decide +kernel)))

theorem holds26_19 : Block.ok 18 data26_19 :=
  Block.pass (b := (Block.add (Block.part data27_23 1480 2571) (Block.part data27_24 0 2398))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_23 1480 2571 (by decide +kernel)) (Block.ok.part holds27_24 0 2398 (by decide +kernel)))

theorem holds26_18 : Block.ok 18 data26_18 :=
  Block.pass (b := (Block.add (Block.part data27_22 554 3497) (Block.part data27_23 0 1480))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_22 554 3497 (by decide +kernel)) (Block.ok.part holds27_23 0 1480 (by decide +kernel)))

theorem holds26_17 : Block.ok 18 data26_17 :=
  Block.pass (b := (Block.add (Block.part data27_20 3542 509) (Block.add data27_21 (Block.part data27_22 0 554)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_20 3542 509 (by decide +kernel)) (Block.ok.add holds27_21 (Block.ok.part holds27_22 0 554 (by decide +kernel))))

theorem holds26_16 : Block.ok 18 data26_16 :=
  Block.pass (b := (Block.add (Block.part data27_19 2445 1606) (Block.part data27_20 0 3542))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_19 2445 1606 (by decide +kernel)) (Block.ok.part holds27_20 0 3542 (by decide +kernel)))

theorem holds26_15 : Block.ok 18 data26_15 :=
  Block.pass (b := (Block.add (Block.part data27_18 1391 2660) (Block.part data27_19 0 2445))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_18 1391 2660 (by decide +kernel)) (Block.ok.part holds27_19 0 2445 (by decide +kernel)))

theorem holds26_14 : Block.ok 18 data26_14 :=
  Block.pass (b := (Block.add (Block.part data27_17 189 3862) (Block.part data27_18 0 1391))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_17 189 3862 (by decide +kernel)) (Block.ok.part holds27_18 0 1391 (by decide +kernel)))

theorem holds26_13 : Block.ok 18 data26_13 :=
  Block.pass (b := (Block.add (Block.part data27_15 3041 1010) (Block.add data27_16 (Block.part data27_17 0 189)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_15 3041 1010 (by decide +kernel)) (Block.ok.add holds27_16 (Block.ok.part holds27_17 0 189 (by decide +kernel))))

theorem holds26_12 : Block.ok 18 data26_12 :=
  Block.pass (b := (Block.add (Block.part data27_14 1944 2107) (Block.part data27_15 0 3041))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_14 1944 2107 (by decide +kernel)) (Block.ok.part holds27_15 0 3041 (by decide +kernel)))

theorem holds26_11 : Block.ok 18 data26_11 :=
  Block.pass (b := (Block.add (Block.part data27_13 908 3143) (Block.part data27_14 0 1944))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_13 908 3143 (by decide +kernel)) (Block.ok.part holds27_14 0 1944 (by decide +kernel)))

theorem holds26_10 : Block.ok 18 data26_10 :=
  Block.pass (b := (Block.add (Block.part data27_11 3793 258) (Block.add data27_12 (Block.part data27_13 0 908)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_11 3793 258 (by decide +kernel)) (Block.ok.add holds27_12 (Block.ok.part holds27_13 0 908 (by decide +kernel))))

theorem holds26_9 : Block.ok 18 data26_9 :=
  Block.pass (b := (Block.add (Block.part data27_10 2855 1196) (Block.part data27_11 0 3793))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_10 2855 1196 (by decide +kernel)) (Block.ok.part holds27_11 0 3793 (by decide +kernel)))

theorem holds26_8 : Block.ok 18 data26_8 :=
  Block.pass (b := (Block.add (Block.part data27_9 1999 2052) (Block.part data27_10 0 2855))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_9 1999 2052 (by decide +kernel)) (Block.ok.part holds27_10 0 2855 (by decide +kernel)))

theorem holds26_7 : Block.ok 18 data26_7 :=
  Block.pass (b := (Block.add (Block.part data27_8 1064 2987) (Block.part data27_9 0 1999))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_8 1064 2987 (by decide +kernel)) (Block.ok.part holds27_9 0 1999 (by decide +kernel)))

theorem holds26_6 : Block.ok 18 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_7 180 3871) (Block.part data27_8 0 1064))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_7 180 3871 (by decide +kernel)) (Block.ok.part holds27_8 0 1064 (by decide +kernel)))

theorem holds26_5 : Block.ok 18 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_5 3449 602) (Block.add data27_6 (Block.part data27_7 0 180)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 3449 602 (by decide +kernel)) (Block.ok.add holds27_6 (Block.ok.part holds27_7 0 180 (by decide +kernel))))

theorem holds26_4 : Block.ok 18 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_4 2690 1361) (Block.part data27_5 0 3449))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 2690 1361 (by decide +kernel)) (Block.ok.part holds27_5 0 3449 (by decide +kernel)))

theorem holds26_3 : Block.ok 18 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_3 1950 2101) (Block.part data27_4 0 2690))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 1950 2101 (by decide +kernel)) (Block.ok.part holds27_4 0 2690 (by decide +kernel)))

theorem holds26_2 : Block.ok 18 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_2 1215 2836) (Block.part data27_3 0 1950))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 1215 2836 (by decide +kernel)) (Block.ok.part holds27_3 0 1950 (by decide +kernel)))

theorem holds26_1 : Block.ok 18 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_1 560 3491) (Block.part data27_2 0 1215))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 560 3491 (by decide +kernel)) (Block.ok.part holds27_2 0 1215 (by decide +kernel)))

theorem holds26_0 : Block.ok 18 data26_0 :=
  Block.pass (b := (Block.add data27_0 (Block.part data27_1 0 560))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add holds27_0 (Block.ok.part holds27_1 0 560 (by decide +kernel)))

theorem holds25_16 : Block.ok 18 data25_16 :=
  Block.pass (b := (Block.add (Block.part data26_20 3010 972) data26_21)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_20 3010 972 (by decide +kernel)) holds26_21)

theorem holds25_15 : Block.ok 18 data25_15 :=
  Block.pass (b := (Block.add (Block.part data26_19 1873 2110) (Block.part data26_20 0 3010))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_19 1873 2110 (by decide +kernel)) (Block.ok.part holds26_20 0 3010 (by decide +kernel)))

theorem holds25_14 : Block.ok 18 data25_14 :=
  Block.pass (b := (Block.add (Block.part data26_18 860 3122) (Block.part data26_19 0 1873))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_18 860 3122 (by decide +kernel)) (Block.ok.part holds26_19 0 1873 (by decide +kernel)))

theorem holds25_13 : Block.ok 18 data25_13 :=
  Block.pass (b := (Block.add (Block.part data26_16 3742 241) (Block.add data26_17 (Block.part data26_18 0 860)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_16 3742 241 (by decide +kernel)) (Block.ok.add holds26_17 (Block.ok.part holds26_18 0 860 (by decide +kernel))))

theorem holds25_12 : Block.ok 18 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_15 2489 1493) (Block.part data26_16 0 3742))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_15 2489 1493 (by decide +kernel)) (Block.ok.part holds26_16 0 3742 (by decide +kernel)))

theorem holds25_11 : Block.ok 18 data25_11 :=
  Block.pass (b := (Block.add (Block.part data26_14 1194 2788) (Block.part data26_15 0 2489))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_14 1194 2788 (by decide +kernel)) (Block.ok.part holds26_15 0 2489 (by decide +kernel)))

theorem holds25_10 : Block.ok 18 data25_10 :=
  Block.pass (b := (Block.add (Block.part data26_12 3899 83) (Block.add data26_13 (Block.part data26_14 0 1194)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_12 3899 83 (by decide +kernel)) (Block.ok.add holds26_13 (Block.ok.part holds26_14 0 1194 (by decide +kernel))))
