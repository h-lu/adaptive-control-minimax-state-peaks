module

public import PeakReview.Proofs.Edge16S034.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,138 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S034
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_23 : Block.ok 16 data25_23 :=
  Block.pass (b := (Block.add (Block.part data26_18 551 3411) (Block.part data26_19 0 248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_18 551 3411 (by decide +kernel)) (Block.ok.part holds26_19 0 248 (by decide +kernel)))

theorem holds25_22 : Block.ok 16 data25_22 :=
  Block.pass (b := (Block.add (Block.part data26_17 885 3077) (Block.part data26_18 0 551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_17 885 3077 (by decide +kernel)) (Block.ok.part holds26_18 0 551 (by decide +kernel)))

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.add (Block.part data26_16 1197 2765) (Block.part data26_17 0 885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_16 1197 2765 (by decide +kernel)) (Block.ok.part holds26_17 0 885 (by decide +kernel)))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.add (Block.part data26_15 1396 2566) (Block.part data26_16 0 1197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_15 1396 2566 (by decide +kernel)) (Block.ok.part holds26_16 0 1197 (by decide +kernel)))

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part data26_14 1717 2245) (Block.part data26_15 0 1396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_14 1717 2245 (by decide +kernel)) (Block.ok.part holds26_15 0 1396 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.add (Block.part data26_13 1930 2031) (Block.part data26_14 0 1717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_13 1930 2031 (by decide +kernel)) (Block.ok.part holds26_14 0 1717 (by decide +kernel)))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.add (Block.part data26_12 2458 1504) (Block.part data26_13 0 1930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_12 2458 1504 (by decide +kernel)) (Block.ok.part holds26_13 0 1930 (by decide +kernel)))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.add (Block.part data26_11 2884 1078) (Block.part data26_12 0 2458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_11 2884 1078 (by decide +kernel)) (Block.ok.part holds26_12 0 2458 (by decide +kernel)))

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.add (Block.part data26_10 3503 459) (Block.part data26_11 0 2884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_10 3503 459 (by decide +kernel)) (Block.ok.part holds26_11 0 2884 (by decide +kernel)))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.part data26_10 278 3225)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_10 278 3225 (by decide +kernel))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.add (Block.part data26_9 1043 2919) (Block.part data26_10 0 278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_9 1043 2919 (by decide +kernel)) (Block.ok.part holds26_10 0 278 (by decide +kernel)))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_8 1840 2122) (Block.part data26_9 0 1043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_8 1840 2122 (by decide +kernel)) (Block.ok.part holds26_9 0 1043 (by decide +kernel)))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.add (Block.part data26_7 2681 1281) (Block.part data26_8 0 1840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 2681 1281 (by decide +kernel)) (Block.ok.part holds26_8 0 1840 (by decide +kernel)))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.add (Block.part data26_6 3807 154) (Block.part data26_7 0 2681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 3807 154 (by decide +kernel)) (Block.ok.part holds26_7 0 2681 (by decide +kernel)))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.part data26_6 811 2996)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_6 811 2996 (by decide +kernel))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_5 1600 2362) (Block.part data26_6 0 811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 1600 2362 (by decide +kernel)) (Block.ok.part holds26_6 0 811 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_4 2417 1545) (Block.part data26_5 0 1600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 2417 1545 (by decide +kernel)) (Block.ok.part holds26_5 0 1600 (by decide +kernel)))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_3 3495 467) (Block.part data26_4 0 2417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 3495 467 (by decide +kernel)) (Block.ok.part holds26_4 0 2417 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.part data26_3 613 2882)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_3 613 2882 (by decide +kernel))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_2 1884 2078) (Block.part data26_3 0 613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 1884 2078 (by decide +kernel)) (Block.ok.part holds26_3 0 613 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_1 2979 983) (Block.part data26_2 0 1884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 2979 983 (by decide +kernel)) (Block.ok.part holds26_2 0 1884 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.part data26_1 333 2646)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 333 2646 (by decide +kernel))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 1939 2022) (Block.part data26_1 0 333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 1939 2022 (by decide +kernel)) (Block.ok.part holds26_1 0 333 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1939)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1939 (by decide +kernel))

theorem holds24_39 : Block.ok 16 data24_39 :=
  Block.pass (b := (Block.add (Block.part data25_39 3450 501) data25_40)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_39 3450 501 (by decide +kernel)) holds25_40)

theorem holds24_38 : Block.ok 16 data24_38 :=
  Block.pass (b := (Block.add (Block.part data25_38 2951 1000) (Block.part data25_39 0 3450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_38 2951 1000 (by decide +kernel)) (Block.ok.part holds25_39 0 3450 (by decide +kernel)))

theorem holds24_37 : Block.ok 16 data24_37 :=
  Block.pass (b := (Block.add (Block.part data25_37 2565 1386) (Block.part data25_38 0 2951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_37 2565 1386 (by decide +kernel)) (Block.ok.part holds25_38 0 2951 (by decide +kernel)))

theorem holds24_36 : Block.ok 16 data24_36 :=
  Block.pass (b := (Block.add (Block.part data25_36 2294 1658) (Block.part data25_37 0 2565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_36 2294 1658 (by decide +kernel)) (Block.ok.part holds25_37 0 2565 (by decide +kernel)))

theorem holds24_35 : Block.ok 16 data24_35 :=
  Block.pass (b := (Block.add (Block.part data25_35 1915 2036) (Block.part data25_36 0 2294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_35 1915 2036 (by decide +kernel)) (Block.ok.part holds25_36 0 2294 (by decide +kernel)))

theorem holds24_34 : Block.ok 16 data24_34 :=
  Block.pass (b := (Block.add (Block.part data25_34 1608 2343) (Block.part data25_35 0 1915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_34 1608 2343 (by decide +kernel)) (Block.ok.part holds25_35 0 1915 (by decide +kernel)))

theorem holds24_33 : Block.ok 16 data24_33 :=
  Block.pass (b := (Block.add (Block.part data25_33 1503 2448) (Block.part data25_34 0 1608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_33 1503 2448 (by decide +kernel)) (Block.ok.part holds25_34 0 1608 (by decide +kernel)))

theorem holds24_32 : Block.ok 16 data24_32 :=
  Block.pass (b := (Block.add (Block.part data25_32 1116 2836) (Block.part data25_33 0 1503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_32 1116 2836 (by decide +kernel)) (Block.ok.part holds25_33 0 1503 (by decide +kernel)))

theorem holds24_31 : Block.ok 16 data24_31 :=
  Block.pass (b := (Block.add (Block.part data25_31 632 3319) (Block.part data25_32 0 1116))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_31 632 3319 (by decide +kernel)) (Block.ok.part holds25_32 0 1116 (by decide +kernel)))

theorem holds24_30 : Block.ok 16 data24_30 :=
  Block.pass (b := (Block.add (Block.part data25_30 247 3704) (Block.part data25_31 0 632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_30 247 3704 (by decide +kernel)) (Block.ok.part holds25_31 0 632 (by decide +kernel)))

theorem holds24_29 : Block.ok 16 data24_29 :=
  Block.pass (b := (Block.add (Block.part data25_29 70 3881) (Block.part data25_30 0 247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_29 70 3881 (by decide +kernel)) (Block.ok.part holds25_30 0 247 (by decide +kernel)))

theorem holds24_28 : Block.ok 16 data24_28 :=
  Block.pass (b := (Block.add (Block.part data25_27 3758 193) (Block.add data25_28 (Block.part data25_29 0 70)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_27 3758 193 (by decide +kernel)) (Block.ok.add holds25_28 (Block.ok.part holds25_29 0 70 (by decide +kernel))))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part data25_26 3501 450) (Block.part data25_27 0 3758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_26 3501 450 (by decide +kernel)) (Block.ok.part holds25_27 0 3758 (by decide +kernel)))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part data25_25 3253 698) (Block.part data25_26 0 3501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_25 3253 698 (by decide +kernel)) (Block.ok.part holds25_26 0 3501 (by decide +kernel)))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part data25_24 2924 1028) (Block.part data25_25 0 3253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_24 2924 1028 (by decide +kernel)) (Block.ok.part holds25_25 0 3253 (by decide +kernel)))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part data25_23 2448 1503) (Block.part data25_24 0 2924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_23 2448 1503 (by decide +kernel)) (Block.ok.part holds25_24 0 2924 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_22 1970 1981) (Block.part data25_23 0 2448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_22 1970 1981 (by decide +kernel)) (Block.ok.part holds25_23 0 2448 (by decide +kernel)))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_21 1506 2445) (Block.part data25_22 0 1970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_21 1506 2445 (by decide +kernel)) (Block.ok.part holds25_22 0 1970 (by decide +kernel)))
