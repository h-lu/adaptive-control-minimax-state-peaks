module

public import PeakReview.Proofs.Edge16S051.Part00076

/-! Terminal root 16. The kernel checks every transition on 163,712 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_21 3848 101) (Block.add data16_22 (Block.part data16_23 0 1394)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 3848 101 (by decide +kernel)) (Block.ok.add holds16_22 (Block.ok.part holds16_23 0 1394 (by decide +kernel))))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_20 2282 1667) (Block.part data16_21 0 3848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 2282 1667 (by decide +kernel)) (Block.ok.part holds16_21 0 3848 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_19 790 3159) (Block.part data16_20 0 2282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 790 3159 (by decide +kernel)) (Block.ok.part holds16_20 0 2282 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_17 3111 838) (Block.add data16_18 (Block.part data16_19 0 790)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 3111 838 (by decide +kernel)) (Block.ok.add holds16_18 (Block.ok.part holds16_19 0 790 (by decide +kernel))))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_16 1519 2430) (Block.part data16_17 0 3111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 1519 2430 (by decide +kernel)) (Block.ok.part holds16_17 0 3111 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_14 3805 144) (Block.add data16_15 (Block.part data16_16 0 1519)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 3805 144 (by decide +kernel)) (Block.ok.add holds16_15 (Block.ok.part holds16_16 0 1519 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 2241 1708) (Block.part data16_14 0 3805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 2241 1708 (by decide +kernel)) (Block.ok.part holds16_14 0 3805 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 731 3218) (Block.part data16_13 0 2241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 731 3218 (by decide +kernel)) (Block.ok.part holds16_13 0 2241 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 3322 627) (Block.add data16_11 (Block.part data16_12 0 731)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 3322 627 (by decide +kernel)) (Block.ok.add holds16_11 (Block.ok.part holds16_12 0 731 (by decide +kernel))))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 1814 2135) (Block.part data16_10 0 3322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 1814 2135 (by decide +kernel)) (Block.ok.part holds16_10 0 3322 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 419 3530) (Block.part data16_9 0 1814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 419 3530 (by decide +kernel)) (Block.ok.part holds16_9 0 1814 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 3017 932) (Block.add data16_7 (Block.part data16_8 0 419)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 3017 932 (by decide +kernel)) (Block.ok.add holds16_7 (Block.ok.part holds16_8 0 419 (by decide +kernel))))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 1686 2263) (Block.part data16_6 0 3017))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 1686 2263 (by decide +kernel)) (Block.ok.part holds16_6 0 3017 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 344 3605) (Block.part data16_5 0 1686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 344 3605 (by decide +kernel)) (Block.ok.part holds16_5 0 1686 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2877 1072) (Block.add data16_3 (Block.part data16_4 0 344)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2877 1072 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 344 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1483 2466) (Block.part data16_2 0 2877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1483 2466 (by decide +kernel)) (Block.ok.part holds16_2 0 2877 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1483 (by decide +kernel)))

theorem holds14_16 : Block.ok 16 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_20 3444 482) data15_21)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 3444 482 (by decide +kernel)) holds15_21)

theorem holds14_15 : Block.ok 16 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_19 2705 1221) (Block.part data15_20 0 3444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 2705 1221 (by decide +kernel)) (Block.ok.part holds15_20 0 3444 (by decide +kernel)))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_18 1784 2142) (Block.part data15_19 0 2705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 1784 2142 (by decide +kernel)) (Block.ok.part holds15_19 0 2705 (by decide +kernel)))

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_17 741 3185) (Block.part data15_18 0 1784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 741 3185 (by decide +kernel)) (Block.ok.part holds15_18 0 1784 (by decide +kernel)))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_15 3499 427) (Block.add data15_16 (Block.part data15_17 0 741)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 3499 427 (by decide +kernel)) (Block.ok.add holds15_16 (Block.ok.part holds15_17 0 741 (by decide +kernel))))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_14 2199 1727) (Block.part data15_15 0 3499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 2199 1727 (by decide +kernel)) (Block.ok.part holds15_15 0 3499 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_13 870 3056) (Block.part data15_14 0 2199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 870 3056 (by decide +kernel)) (Block.ok.part holds15_14 0 2199 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_11 3465 461) (Block.add data15_12 (Block.part data15_13 0 870)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 3465 461 (by decide +kernel)) (Block.ok.add holds15_12 (Block.ok.part holds15_13 0 870 (by decide +kernel))))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 2083 1843) (Block.part data15_11 0 3465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 2083 1843 (by decide +kernel)) (Block.ok.part holds15_11 0 3465 (by decide +kernel)))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 807 3119) (Block.part data15_10 0 2083))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 807 3119 (by decide +kernel)) (Block.ok.part holds15_10 0 2083 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 3618 308) (Block.add data15_8 (Block.part data15_9 0 807)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 3618 308 (by decide +kernel)) (Block.ok.add holds15_8 (Block.ok.part holds15_9 0 807 (by decide +kernel))))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 2396 1530) (Block.part data15_7 0 3618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 2396 1530 (by decide +kernel)) (Block.ok.part holds15_7 0 3618 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 1133 2793) (Block.part data15_6 0 2396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 1133 2793 (by decide +kernel)) (Block.ok.part holds15_6 0 2396 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 3719 207) (Block.add data15_4 (Block.part data15_5 0 1133)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 3719 207 (by decide +kernel)) (Block.ok.add holds15_4 (Block.ok.part holds15_5 0 1133 (by decide +kernel))))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2485 1441) (Block.part data15_3 0 3719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2485 1441 (by decide +kernel)) (Block.ok.part holds15_3 0 3719 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1266 2660) (Block.part data15_2 0 2485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1266 2660 (by decide +kernel)) (Block.ok.part holds15_2 0 2485 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1266 (by decide +kernel)))

theorem holds13_14 : Block.ok 16 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_15 3796 128) data14_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 3796 128 (by decide +kernel)) holds14_16)

theorem holds13_13 : Block.ok 16 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_14 3530 395) (Block.part data14_15 0 3796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 3530 395 (by decide +kernel)) (Block.ok.part holds14_15 0 3796 (by decide +kernel)))

theorem holds13_12 : Block.ok 16 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_13 3245 679) (Block.part data14_14 0 3530))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 3245 679 (by decide +kernel)) (Block.ok.part holds14_14 0 3530 (by decide +kernel)))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_12 2826 1099) (Block.part data14_13 0 3245))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 2826 1099 (by decide +kernel)) (Block.ok.part holds14_13 0 3245 (by decide +kernel)))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_11 2414 1510) (Block.part data14_12 0 2826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 2414 1510 (by decide +kernel)) (Block.ok.part holds14_12 0 2826 (by decide +kernel)))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_10 1922 2003) (Block.part data14_11 0 2414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 1922 2003 (by decide +kernel)) (Block.ok.part holds14_11 0 2414 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_9 1323 2601) (Block.part data14_10 0 1922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 1323 2601 (by decide +kernel)) (Block.ok.part holds14_10 0 1922 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 781 3144) (Block.part data14_9 0 1323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 781 3144 (by decide +kernel)) (Block.ok.part holds14_9 0 1323 (by decide +kernel)))
