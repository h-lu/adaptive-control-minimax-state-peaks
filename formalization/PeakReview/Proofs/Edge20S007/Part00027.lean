module

public import PeakReview.Proofs.Edge20S007.Part00020

/-! Terminal root 20. The kernel checks every transition on 161,806 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_16 : Block.ok 20 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_14 2895 983) (Block.part data22_15 0 1502))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 2895 983 (by decide +kernel)) (Block.ok.part holds22_15 0 1502 (by decide +kernel)))

theorem holds21_15 : Block.ok 20 data21_15 :=
  Block.pass (b := (Block.part data22_14 34 2861)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_14 34 2861 (by decide +kernel))

theorem holds21_14 : Block.ok 20 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_13 1002 2876) (Block.part data22_14 0 34))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 1002 2876 (by decide +kernel)) (Block.ok.part holds22_14 0 34 (by decide +kernel)))

theorem holds21_13 : Block.ok 20 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_12 2002 1876) (Block.part data22_13 0 1002))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 2002 1876 (by decide +kernel)) (Block.ok.part holds22_13 0 1002 (by decide +kernel)))

theorem holds21_12 : Block.ok 20 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_11 3109 769) (Block.part data22_12 0 2002))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 3109 769 (by decide +kernel)) (Block.ok.part holds22_12 0 2002 (by decide +kernel)))

theorem holds21_11 : Block.ok 20 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_10 3791 87) (Block.part data22_11 0 3109))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 3791 87 (by decide +kernel)) (Block.ok.part holds22_11 0 3109 (by decide +kernel)))

theorem holds21_10 : Block.ok 20 data21_10 :=
  Block.pass (b := (Block.part data22_10 608 3183)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_10 608 3183 (by decide +kernel))

theorem holds21_9 : Block.ok 20 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_9 1383 2495) (Block.part data22_10 0 608))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1383 2495 (by decide +kernel)) (Block.ok.part holds22_10 0 608 (by decide +kernel)))

theorem holds21_8 : Block.ok 20 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_8 1822 2056) (Block.part data22_9 0 1383))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1822 2056 (by decide +kernel)) (Block.ok.part holds22_9 0 1383 (by decide +kernel)))

theorem holds21_7 : Block.ok 20 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_7 1982 1897) (Block.part data22_8 0 1822))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 1982 1897 (by decide +kernel)) (Block.ok.part holds22_8 0 1822 (by decide +kernel)))

theorem holds21_6 : Block.ok 20 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_6 1889 1989) (Block.part data22_7 0 1982))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1889 1989 (by decide +kernel)) (Block.ok.part holds22_7 0 1982 (by decide +kernel)))

theorem holds21_5 : Block.ok 20 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_5 1594 2284) (Block.part data22_6 0 1889))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1594 2284 (by decide +kernel)) (Block.ok.part holds22_6 0 1889 (by decide +kernel)))

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_4 1351 2527) (Block.part data22_5 0 1594))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1351 2527 (by decide +kernel)) (Block.ok.part holds22_5 0 1594 (by decide +kernel)))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_3 869 3009) (Block.part data22_4 0 1351))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 869 3009 (by decide +kernel)) (Block.ok.part holds22_4 0 1351 (by decide +kernel)))

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_2 570 3308) (Block.part data22_3 0 869))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 570 3308 (by decide +kernel)) (Block.ok.part holds22_3 0 869 (by decide +kernel)))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_1 371 3507) (Block.part data22_2 0 570))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 371 3507 (by decide +kernel)) (Block.ok.part holds22_2 0 570 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.add data22_0 (Block.part data22_1 0 371))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds22_0 (Block.ok.part holds22_1 0 371 (by decide +kernel)))

theorem holds20_20 : Block.ok 20 data20_20 :=
  Block.pass (b := (Block.part data21_17 494 3335)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_17 494 3335 (by decide +kernel))

theorem holds20_19 : Block.ok 20 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_16 1530 2299) (Block.part data21_17 0 494))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 1530 2299 (by decide +kernel)) (Block.ok.part holds21_17 0 494 (by decide +kernel)))

theorem holds20_18 : Block.ok 20 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_15 2750 1079) (Block.part data21_16 0 1530))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 2750 1079 (by decide +kernel)) (Block.ok.part holds21_16 0 1530 (by decide +kernel)))

theorem holds20_17 : Block.ok 20 data20_17 :=
  Block.pass (b := (Block.part data21_15 202 2548)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_15 202 2548 (by decide +kernel))

theorem holds20_16 : Block.ok 20 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_14 1348 2481) (Block.part data21_15 0 202))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 1348 2481 (by decide +kernel)) (Block.ok.part holds21_15 0 202 (by decide +kernel)))

theorem holds20_15 : Block.ok 20 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_13 2259 1569) (Block.part data21_14 0 1348))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2259 1569 (by decide +kernel)) (Block.ok.part holds21_14 0 1348 (by decide +kernel)))

theorem holds20_14 : Block.ok 20 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_12 3205 624) (Block.part data21_13 0 2259))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3205 624 (by decide +kernel)) (Block.ok.part holds21_13 0 2259 (by decide +kernel)))

theorem holds20_13 : Block.ok 20 data20_13 :=
  Block.pass (b := (Block.part data21_12 348 2857)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_12 348 2857 (by decide +kernel))

theorem holds20_12 : Block.ok 20 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_11 1363 2466) (Block.part data21_12 0 348))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 1363 2466 (by decide +kernel)) (Block.ok.part holds21_12 0 348 (by decide +kernel)))

theorem holds20_11 : Block.ok 20 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_10 2119 1710) (Block.part data21_11 0 1363))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2119 1710 (by decide +kernel)) (Block.ok.part holds21_11 0 1363 (by decide +kernel)))

theorem holds20_10 : Block.ok 20 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_9 2924 904) (Block.part data21_10 0 2119))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2924 904 (by decide +kernel)) (Block.ok.part holds21_10 0 2119 (by decide +kernel)))

theorem holds20_9 : Block.ok 20 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_8 3507 322) (Block.part data21_9 0 2924))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3507 322 (by decide +kernel)) (Block.ok.part holds21_9 0 2924 (by decide +kernel)))

theorem holds20_8 : Block.ok 20 data20_8 :=
  Block.pass (b := (Block.part data21_8 109 3398)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 109 3398 (by decide +kernel))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_7 347 3482) (Block.part data21_8 0 109))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 347 3482 (by decide +kernel)) (Block.ok.part holds21_8 0 109 (by decide +kernel)))

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_6 305 3524) (Block.part data21_7 0 347))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 305 3524 (by decide +kernel)) (Block.ok.part holds21_7 0 347 (by decide +kernel)))

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_5 180 3649) (Block.part data21_6 0 305))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 180 3649 (by decide +kernel)) (Block.ok.part holds21_6 0 305 (by decide +kernel)))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_4 50 3778) (Block.part data21_5 0 180))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 50 3778 (by decide +kernel)) (Block.ok.part holds21_5 0 180 (by decide +kernel)))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 3733 96) (Block.add data21_3 (Block.part data21_4 0 50)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3733 96 (by decide +kernel)) (Block.ok.add holds21_3 (Block.ok.part holds21_4 0 50 (by decide +kernel))))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 3673 156) (Block.part data21_2 0 3733))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3673 156 (by decide +kernel)) (Block.ok.part holds21_2 0 3733 (by decide +kernel)))

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3783 45) (Block.part data21_1 0 3673))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3783 45 (by decide +kernel)) (Block.ok.part holds21_1 0 3673 (by decide +kernel)))

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3783)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3783 (by decide +kernel))

theorem holds19_22 : Block.ok 20 data19_22 :=
  Block.pass (b := (Block.part data20_20 466 3376)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_20 466 3376 (by decide +kernel))

theorem holds19_21 : Block.ok 20 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_19 1199 2643) (Block.part data20_20 0 466))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 1199 2643 (by decide +kernel)) (Block.ok.part holds20_20 0 466 (by decide +kernel)))

theorem holds19_20 : Block.ok 20 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_18 1746 2096) (Block.part data20_19 0 1199))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 1746 2096 (by decide +kernel)) (Block.ok.part holds20_19 0 1199 (by decide +kernel)))

theorem holds19_19 : Block.ok 20 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_17 2284 1558) (Block.part data20_18 0 1746))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 2284 1558 (by decide +kernel)) (Block.ok.part holds20_18 0 1746 (by decide +kernel)))
