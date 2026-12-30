module

public import PeakReview.Proofs.Edge16S105.Part00013

/-! Terminal root 16. The kernel checks every transition on 169,019 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S105
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_31 : Block.ok 16 data25_31 :=
  Block.pass (b := (Block.add (Block.part data26_34 3735 255) (Block.add data26_35 (Block.part data26_36 0 68)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_34 3735 255 (by decide +kernel)) (Block.ok.add holds26_35 (Block.ok.part holds26_36 0 68 (by decide +kernel))))

theorem holds25_30 : Block.ok 16 data25_30 :=
  Block.pass (b := (Block.add (Block.part data26_33 3192 798) (Block.part data26_34 0 3735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_33 3192 798 (by decide +kernel)) (Block.ok.part holds26_34 0 3735 (by decide +kernel)))

theorem holds25_29 : Block.ok 16 data25_29 :=
  Block.pass (b := (Block.add (Block.part data26_32 2667 1323) (Block.part data26_33 0 3192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_32 2667 1323 (by decide +kernel)) (Block.ok.part holds26_33 0 3192 (by decide +kernel)))

theorem holds25_28 : Block.ok 16 data25_28 :=
  Block.pass (b := (Block.add (Block.part data26_31 2500 1490) (Block.part data26_32 0 2667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_31 2500 1490 (by decide +kernel)) (Block.ok.part holds26_32 0 2667 (by decide +kernel)))

theorem holds25_27 : Block.ok 16 data25_27 :=
  Block.pass (b := (Block.add (Block.part data26_30 2243 1747) (Block.part data26_31 0 2500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_30 2243 1747 (by decide +kernel)) (Block.ok.part holds26_31 0 2500 (by decide +kernel)))

theorem holds25_26 : Block.ok 16 data25_26 :=
  Block.pass (b := (Block.add (Block.part data26_29 1954 2036) (Block.part data26_30 0 2243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_29 1954 2036 (by decide +kernel)) (Block.ok.part holds26_30 0 2243 (by decide +kernel)))

theorem holds25_25 : Block.ok 16 data25_25 :=
  Block.pass (b := (Block.add (Block.part data26_28 1477 2513) (Block.part data26_29 0 1954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_28 1477 2513 (by decide +kernel)) (Block.ok.part holds26_29 0 1954 (by decide +kernel)))

theorem holds25_24 : Block.ok 16 data25_24 :=
  Block.pass (b := (Block.add (Block.part data26_27 918 3072) (Block.part data26_28 0 1477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_27 918 3072 (by decide +kernel)) (Block.ok.part holds26_28 0 1477 (by decide +kernel)))

theorem holds25_23 : Block.ok 16 data25_23 :=
  Block.pass (b := (Block.add (Block.part data26_26 231 3760) (Block.part data26_27 0 918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_26 231 3760 (by decide +kernel)) (Block.ok.part holds26_27 0 918 (by decide +kernel)))

theorem holds25_22 : Block.ok 16 data25_22 :=
  Block.pass (b := (Block.add (Block.part data26_24 3700 290) (Block.add data26_25 (Block.part data26_26 0 231)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_24 3700 290 (by decide +kernel)) (Block.ok.add holds26_25 (Block.ok.part holds26_26 0 231 (by decide +kernel))))

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.add (Block.part data26_23 3309 681) (Block.part data26_24 0 3700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_23 3309 681 (by decide +kernel)) (Block.ok.part holds26_24 0 3700 (by decide +kernel)))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.add (Block.part data26_22 3095 895) (Block.part data26_23 0 3309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_22 3095 895 (by decide +kernel)) (Block.ok.part holds26_23 0 3309 (by decide +kernel)))

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part data26_21 2954 1036) (Block.part data26_22 0 3095))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_21 2954 1036 (by decide +kernel)) (Block.ok.part holds26_22 0 3095 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.add (Block.part data26_20 2748 1242) (Block.part data26_21 0 2954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_20 2748 1242 (by decide +kernel)) (Block.ok.part holds26_21 0 2954 (by decide +kernel)))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.add (Block.part data26_19 2348 1642) (Block.part data26_20 0 2748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_19 2348 1642 (by decide +kernel)) (Block.ok.part holds26_20 0 2748 (by decide +kernel)))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.add (Block.part data26_18 2025 1965) (Block.part data26_19 0 2348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_18 2025 1965 (by decide +kernel)) (Block.ok.part holds26_19 0 2348 (by decide +kernel)))

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.add (Block.part data26_17 1406 2584) (Block.part data26_18 0 2025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_17 1406 2584 (by decide +kernel)) (Block.ok.part holds26_18 0 2025 (by decide +kernel)))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.add (Block.part data26_16 789 3201) (Block.part data26_17 0 1406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_16 789 3201 (by decide +kernel)) (Block.ok.part holds26_17 0 1406 (by decide +kernel)))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.add (Block.part data26_15 202 3788) (Block.part data26_16 0 789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_15 202 3788 (by decide +kernel)) (Block.ok.part holds26_16 0 789 (by decide +kernel)))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_13 3453 538) (Block.add data26_14 (Block.part data26_15 0 202)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_13 3453 538 (by decide +kernel)) (Block.ok.add holds26_14 (Block.ok.part holds26_15 0 202 (by decide +kernel))))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.add (Block.part data26_12 2601 1389) (Block.part data26_13 0 3453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_12 2601 1389 (by decide +kernel)) (Block.ok.part holds26_13 0 3453 (by decide +kernel)))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.add (Block.part data26_11 1841 2149) (Block.part data26_12 0 2601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_11 1841 2149 (by decide +kernel)) (Block.ok.part holds26_12 0 2601 (by decide +kernel)))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.add (Block.part data26_10 1088 2902) (Block.part data26_11 0 1841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_10 1088 2902 (by decide +kernel)) (Block.ok.part holds26_11 0 1841 (by decide +kernel)))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_9 501 3489) (Block.part data26_10 0 1088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_9 501 3489 (by decide +kernel)) (Block.ok.part holds26_10 0 1088 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_7 3967 23) (Block.add data26_8 (Block.part data26_9 0 501)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 3967 23 (by decide +kernel)) (Block.ok.add holds26_8 (Block.ok.part holds26_9 0 501 (by decide +kernel))))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_6 3411 579) (Block.part data26_7 0 3967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 3411 579 (by decide +kernel)) (Block.ok.part holds26_7 0 3967 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_5 2974 1016) (Block.part data26_6 0 3411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 2974 1016 (by decide +kernel)) (Block.ok.part holds26_6 0 3411 (by decide +kernel)))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_4 2382 1608) (Block.part data26_5 0 2974))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 2382 1608 (by decide +kernel)) (Block.ok.part holds26_5 0 2974 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_3 1724 2266) (Block.part data26_4 0 2382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 1724 2266 (by decide +kernel)) (Block.ok.part holds26_4 0 2382 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_2 1186 2804) (Block.part data26_3 0 1724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 1186 2804 (by decide +kernel)) (Block.ok.part holds26_3 0 1724 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_1 494 3496) (Block.part data26_2 0 1186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 494 3496 (by decide +kernel)) (Block.ok.part holds26_2 0 1186 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.add data26_0 (Block.part data26_1 0 494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds26_0 (Block.ok.part holds26_1 0 494 (by decide +kernel)))

theorem holds24_29 : Block.ok 16 data24_29 :=
  Block.pass (b := (Block.add (Block.part data25_34 3758 265) data25_35)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_34 3758 265 (by decide +kernel)) holds25_35)

theorem holds24_28 : Block.ok 16 data24_28 :=
  Block.pass (b := (Block.add (Block.part data25_33 3251 772) (Block.part data25_34 0 3758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_33 3251 772 (by decide +kernel)) (Block.ok.part holds25_34 0 3758 (by decide +kernel)))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part data25_32 2695 1329) (Block.part data25_33 0 3251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_32 2695 1329 (by decide +kernel)) (Block.ok.part holds25_33 0 3251 (by decide +kernel)))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part data25_31 1760 2263) (Block.part data25_32 0 2695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_31 1760 2263 (by decide +kernel)) (Block.ok.part holds25_32 0 2695 (by decide +kernel)))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part data25_30 1043 2980) (Block.part data25_31 0 1760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_30 1043 2980 (by decide +kernel)) (Block.ok.part holds25_31 0 1760 (by decide +kernel)))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part data25_29 457 3567) (Block.part data25_30 0 1043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_29 457 3567 (by decide +kernel)) (Block.ok.part holds25_30 0 1043 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_27 3975 48) (Block.add data25_28 (Block.part data25_29 0 457)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_27 3975 48 (by decide +kernel)) (Block.ok.add holds25_28 (Block.ok.part holds25_29 0 457 (by decide +kernel))))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_26 3556 468) (Block.part data25_27 0 3975))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_26 3556 468 (by decide +kernel)) (Block.ok.part holds25_27 0 3975 (by decide +kernel)))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_25 3037 986) (Block.part data25_26 0 3556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_25 3037 986 (by decide +kernel)) (Block.ok.part holds25_26 0 3556 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_24 2460 1563) (Block.part data25_25 0 3037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_24 2460 1563 (by decide +kernel)) (Block.ok.part holds25_25 0 3037 (by decide +kernel)))
