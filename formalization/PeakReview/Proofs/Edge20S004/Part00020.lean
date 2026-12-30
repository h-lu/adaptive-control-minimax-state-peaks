module

public import PeakReview.Proofs.Edge20S004.Part00013

/-! Terminal root 20. The kernel checks every transition on 164,418 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.part data22_1 176 2752)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 176 2752 (by decide +kernel))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 1701 2225) (Block.part data22_1 0 176))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 1701 2225 (by decide +kernel)) (Block.ok.part holds22_1 0 176 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 1701)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 1701 (by decide +kernel))

theorem holds20_22 : Block.ok 20 data20_22 :=
  Block.pass (b := (Block.part data21_18 110 3804)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_18 110 3804 (by decide +kernel))

theorem holds20_21 : Block.ok 20 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_17 307 3607) (Block.part data21_18 0 110))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 307 3607 (by decide +kernel)) (Block.ok.part holds21_18 0 110 (by decide +kernel)))

theorem holds20_20 : Block.ok 20 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_16 485 3428) (Block.part data21_17 0 307))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 485 3428 (by decide +kernel)) (Block.ok.part holds21_17 0 307 (by decide +kernel)))

theorem holds20_19 : Block.ok 20 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_15 777 3137) (Block.part data21_16 0 485))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 777 3137 (by decide +kernel)) (Block.ok.part holds21_16 0 485 (by decide +kernel)))

theorem holds20_18 : Block.ok 20 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_14 892 3021) (Block.part data21_15 0 777))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 892 3021 (by decide +kernel)) (Block.ok.part holds21_15 0 777 (by decide +kernel)))

theorem holds20_17 : Block.ok 20 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_13 1176 2738) (Block.part data21_14 0 892))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 1176 2738 (by decide +kernel)) (Block.ok.part holds21_14 0 892 (by decide +kernel)))

theorem holds20_16 : Block.ok 20 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_12 1307 2606) (Block.part data21_13 0 1176))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 1307 2606 (by decide +kernel)) (Block.ok.part holds21_13 0 1176 (by decide +kernel)))

theorem holds20_15 : Block.ok 20 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_11 1597 2317) (Block.part data21_12 0 1307))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 1597 2317 (by decide +kernel)) (Block.ok.part holds21_12 0 1307 (by decide +kernel)))

theorem holds20_14 : Block.ok 20 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_10 1837 2076) (Block.part data21_11 0 1597))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 1837 2076 (by decide +kernel)) (Block.ok.part holds21_11 0 1597 (by decide +kernel)))

theorem holds20_13 : Block.ok 20 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_9 2305 1609) (Block.part data21_10 0 1837))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2305 1609 (by decide +kernel)) (Block.ok.part holds21_10 0 1837 (by decide +kernel)))

theorem holds20_12 : Block.ok 20 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_8 2663 1250) (Block.part data21_9 0 2305))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 2663 1250 (by decide +kernel)) (Block.ok.part holds21_9 0 2305 (by decide +kernel)))

theorem holds20_11 : Block.ok 20 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_7 2979 935) (Block.part data21_8 0 2663))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 2979 935 (by decide +kernel)) (Block.ok.part holds21_8 0 2663 (by decide +kernel)))

theorem holds20_10 : Block.ok 20 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_6 3641 272) (Block.part data21_7 0 2979))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3641 272 (by decide +kernel)) (Block.ok.part holds21_7 0 2979 (by decide +kernel)))

theorem holds20_9 : Block.ok 20 data20_9 :=
  Block.pass (b := (Block.part data21_6 383 3258)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_6 383 3258 (by decide +kernel))

theorem holds20_8 : Block.ok 20 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_5 1469 2445) (Block.part data21_6 0 383))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 1469 2445 (by decide +kernel)) (Block.ok.part holds21_6 0 383 (by decide +kernel)))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_4 2949 964) (Block.part data21_5 0 1469))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2949 964 (by decide +kernel)) (Block.ok.part holds21_5 0 1469 (by decide +kernel)))

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_3 3900 14) (Block.part data21_4 0 2949))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3900 14 (by decide +kernel)) (Block.ok.part holds21_4 0 2949 (by decide +kernel)))

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.part data21_3 991 2909)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 991 2909 (by decide +kernel))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 2064 1849) (Block.part data21_3 0 991))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2064 1849 (by decide +kernel)) (Block.ok.part holds21_3 0 991 (by decide +kernel)))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_1 3257 657) (Block.part data21_2 0 2064))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3257 657 (by decide +kernel)) (Block.ok.part holds21_2 0 2064 (by decide +kernel)))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.part data21_1 573 2684)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 573 2684 (by decide +kernel))

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2145 1768) (Block.part data21_1 0 573))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2145 1768 (by decide +kernel)) (Block.ok.part holds21_1 0 573 (by decide +kernel)))

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2145)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2145 (by decide +kernel))

theorem holds19_26 : Block.ok 20 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_21 3790 75) data20_22)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 3790 75 (by decide +kernel)) holds20_22)

theorem holds19_25 : Block.ok 20 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_20 3808 57) (Block.part data20_21 0 3790))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 3808 57 (by decide +kernel)) (Block.ok.part holds20_21 0 3790 (by decide +kernel)))

theorem holds19_24 : Block.ok 20 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_19 3636 229) (Block.part data20_20 0 3808))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 3636 229 (by decide +kernel)) (Block.ok.part holds20_20 0 3808 (by decide +kernel)))

theorem holds19_23 : Block.ok 20 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_18 3527 338) (Block.part data20_19 0 3636))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 3527 338 (by decide +kernel)) (Block.ok.part holds20_19 0 3636 (by decide +kernel)))

theorem holds19_22 : Block.ok 20 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_17 3397 469) (Block.part data20_18 0 3527))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 3397 469 (by decide +kernel)) (Block.ok.part holds20_18 0 3527 (by decide +kernel)))

theorem holds19_21 : Block.ok 20 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_16 3324 541) (Block.part data20_17 0 3397))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 3324 541 (by decide +kernel)) (Block.ok.part holds20_17 0 3397 (by decide +kernel)))

theorem holds19_20 : Block.ok 20 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_15 3163 702) (Block.part data20_16 0 3324))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 3163 702 (by decide +kernel)) (Block.ok.part holds20_16 0 3324 (by decide +kernel)))

theorem holds19_19 : Block.ok 20 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_14 3049 816) (Block.part data20_15 0 3163))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 3049 816 (by decide +kernel)) (Block.ok.part holds20_15 0 3163 (by decide +kernel)))

theorem holds19_18 : Block.ok 20 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_13 3057 808) (Block.part data20_14 0 3049))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 3057 808 (by decide +kernel)) (Block.ok.part holds20_14 0 3049 (by decide +kernel)))

theorem holds19_17 : Block.ok 20 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_12 3263 602) (Block.part data20_13 0 3057))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 3263 602 (by decide +kernel)) (Block.ok.part holds20_13 0 3057 (by decide +kernel)))

theorem holds19_16 : Block.ok 20 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_11 3550 316) (Block.part data20_12 0 3263))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 3550 316 (by decide +kernel)) (Block.ok.part holds20_12 0 3263 (by decide +kernel)))

theorem holds19_15 : Block.ok 20 data19_15 :=
  Block.pass (b := (Block.part data20_11 72 3478)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_11 72 3478 (by decide +kernel))

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_10 739 3126) (Block.part data20_11 0 72))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 739 3126 (by decide +kernel)) (Block.ok.part holds20_11 0 72 (by decide +kernel)))

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_9 1469 2396) (Block.part data20_10 0 739))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 1469 2396 (by decide +kernel)) (Block.ok.part holds20_10 0 739 (by decide +kernel)))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_8 2206 1659) (Block.part data20_9 0 1469))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2206 1659 (by decide +kernel)) (Block.ok.part holds20_9 0 1469 (by decide +kernel)))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_7 3503 362) (Block.part data20_8 0 2206))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 3503 362 (by decide +kernel)) (Block.ok.part holds20_8 0 2206 (by decide +kernel)))
