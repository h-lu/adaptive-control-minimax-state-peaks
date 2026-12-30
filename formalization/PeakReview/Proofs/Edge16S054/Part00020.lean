module

public import PeakReview.Proofs.Edge16S054.Part00013

/-! Terminal root 16. The kernel checks every transition on 165,634 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S054
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.add (Block.part data26_16 994 2995) (Block.part data26_17 0 1061))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_16 994 2995 (by decide +kernel)) (Block.ok.part holds26_17 0 1061 (by decide +kernel)))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.add (Block.part data26_15 1127 2861) (Block.part data26_16 0 994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_15 1127 2861 (by decide +kernel)) (Block.ok.part holds26_16 0 994 (by decide +kernel)))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.add (Block.part data26_14 1048 2941) (Block.part data26_15 0 1127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_14 1048 2941 (by decide +kernel)) (Block.ok.part holds26_15 0 1127 (by decide +kernel)))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_13 580 3408) (Block.part data26_14 0 1048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_13 580 3408 (by decide +kernel)) (Block.ok.part holds26_14 0 1048 (by decide +kernel)))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.add (Block.part data26_12 49 3940) (Block.part data26_13 0 580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_12 49 3940 (by decide +kernel)) (Block.ok.part holds26_13 0 580 (by decide +kernel)))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.add (Block.part data26_10 3611 378) (Block.add data26_11 (Block.part data26_12 0 49)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_10 3611 378 (by decide +kernel)) (Block.ok.add holds26_11 (Block.ok.part holds26_12 0 49 (by decide +kernel))))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.add (Block.part data26_9 3179 809) (Block.part data26_10 0 3611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_9 3179 809 (by decide +kernel)) (Block.ok.part holds26_10 0 3611 (by decide +kernel)))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_8 2496 1493) (Block.part data26_9 0 3179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_8 2496 1493 (by decide +kernel)) (Block.ok.part holds26_9 0 3179 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_7 1644 2344) (Block.part data26_8 0 2496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 1644 2344 (by decide +kernel)) (Block.ok.part holds26_8 0 2496 (by decide +kernel)))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_6 644 3345) (Block.part data26_7 0 1644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 644 3345 (by decide +kernel)) (Block.ok.part holds26_7 0 1644 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_4 3498 491) (Block.add data26_5 (Block.part data26_6 0 644)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 3498 491 (by decide +kernel)) (Block.ok.add holds26_5 (Block.ok.part holds26_6 0 644 (by decide +kernel))))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_3 2584 1404) (Block.part data26_4 0 3498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 2584 1404 (by decide +kernel)) (Block.ok.part holds26_4 0 3498 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_2 1711 2278) (Block.part data26_3 0 2584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 1711 2278 (by decide +kernel)) (Block.ok.part holds26_3 0 2584 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_1 1439 2549) (Block.part data26_2 0 1711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 1439 2549 (by decide +kernel)) (Block.ok.part holds26_2 0 1711 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 2318 1670) (Block.part data26_1 0 1439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 2318 1670 (by decide +kernel)) (Block.ok.part holds26_1 0 1439 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 2318)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 2318 (by decide +kernel))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part data25_29 3437 508) data25_30)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_29 3437 508 (by decide +kernel)) holds25_30)

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part data25_28 2363 1583) (Block.part data25_29 0 3437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_28 2363 1583 (by decide +kernel)) (Block.ok.part holds25_29 0 3437 (by decide +kernel)))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part data25_27 1340 2605) (Block.part data25_28 0 2363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_27 1340 2605 (by decide +kernel)) (Block.ok.part holds25_28 0 2363 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_26 756 3190) (Block.part data25_27 0 1340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_26 756 3190 (by decide +kernel)) (Block.ok.part holds25_27 0 1340 (by decide +kernel)))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_24 3817 128) (Block.add data25_25 (Block.part data25_26 0 756)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_24 3817 128 (by decide +kernel)) (Block.ok.add holds25_25 (Block.ok.part holds25_26 0 756 (by decide +kernel))))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_23 3066 880) (Block.part data25_24 0 3817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_23 3066 880 (by decide +kernel)) (Block.ok.part holds25_24 0 3817 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_22 2282 1663) (Block.part data25_23 0 3066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_22 2282 1663 (by decide +kernel)) (Block.ok.part holds25_23 0 3066 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_21 1565 2381) (Block.part data25_22 0 2282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_21 1565 2381 (by decide +kernel)) (Block.ok.part holds25_22 0 2282 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part data25_20 828 3117) (Block.part data25_21 0 1565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_20 828 3117 (by decide +kernel)) (Block.ok.part holds25_21 0 1565 (by decide +kernel)))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_19 208 3738) (Block.part data25_20 0 828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 208 3738 (by decide +kernel)) (Block.ok.part holds25_20 0 828 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_17 3390 555) (Block.add data25_18 (Block.part data25_19 0 208)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_17 3390 555 (by decide +kernel)) (Block.ok.add holds25_18 (Block.ok.part holds25_19 0 208 (by decide +kernel))))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_16 2504 1442) (Block.part data25_17 0 3390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 2504 1442 (by decide +kernel)) (Block.ok.part holds25_17 0 3390 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_15 1790 2155) (Block.part data25_16 0 2504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 1790 2155 (by decide +kernel)) (Block.ok.part holds25_16 0 2504 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_14 1139 2807) (Block.part data25_15 0 1790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 1139 2807 (by decide +kernel)) (Block.ok.part holds25_15 0 1790 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_13 781 3164) (Block.part data25_14 0 1139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 781 3164 (by decide +kernel)) (Block.ok.part holds25_14 0 1139 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_12 81 3864) (Block.part data25_13 0 781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 81 3864 (by decide +kernel)) (Block.ok.part holds25_13 0 781 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_10 3301 644) (Block.add data25_11 (Block.part data25_12 0 81)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 3301 644 (by decide +kernel)) (Block.ok.add holds25_11 (Block.ok.part holds25_12 0 81 (by decide +kernel))))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_9 2816 1130) (Block.part data25_10 0 3301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 2816 1130 (by decide +kernel)) (Block.ok.part holds25_10 0 3301 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_8 2450 1495) (Block.part data25_9 0 2816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 2450 1495 (by decide +kernel)) (Block.ok.part holds25_9 0 2816 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_7 1907 2039) (Block.part data25_8 0 2450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 1907 2039 (by decide +kernel)) (Block.ok.part holds25_8 0 2450 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_6 1148 2797) (Block.part data25_7 0 1907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 1148 2797 (by decide +kernel)) (Block.ok.part holds25_7 0 1907 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_5 206 3739) (Block.part data25_6 0 1148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 206 3739 (by decide +kernel)) (Block.ok.part holds25_6 0 1148 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_3 3241 704) (Block.add data25_4 (Block.part data25_5 0 206)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 3241 704 (by decide +kernel)) (Block.ok.add holds25_4 (Block.ok.part holds25_5 0 206 (by decide +kernel))))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 2309 1637) (Block.part data25_3 0 3241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 2309 1637 (by decide +kernel)) (Block.ok.part holds25_3 0 3241 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 2294 1651) (Block.part data25_2 0 2309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2294 1651 (by decide +kernel)) (Block.ok.part holds25_2 0 2309 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 3053 892) (Block.part data25_1 0 2294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 3053 892 (by decide +kernel)) (Block.ok.part holds25_1 0 2294 (by decide +kernel)))
