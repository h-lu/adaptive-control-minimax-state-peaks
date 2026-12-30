module

public import PeakReview.Proofs.Edge20S008.Part00048

/-! Terminal root 20. The kernel checks every transition on 167,795 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_15 : Block.ok 20 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_17 1755 2241) (Block.part data16_18 0 2301))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 1755 2241 (by decide +kernel)) (Block.ok.part holds16_18 0 2301 (by decide +kernel)))

theorem holds15_14 : Block.ok 20 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_16 1072 2925) (Block.part data16_17 0 1755))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 1072 2925 (by decide +kernel)) (Block.ok.part holds16_17 0 1755 (by decide +kernel)))

theorem holds15_13 : Block.ok 20 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_15 384 3612) (Block.part data16_16 0 1072))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 384 3612 (by decide +kernel)) (Block.ok.part holds16_16 0 1072 (by decide +kernel)))

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_13 3658 339) (Block.add data16_14 (Block.part data16_15 0 384)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 3658 339 (by decide +kernel)) (Block.ok.add holds16_14 (Block.ok.part holds16_15 0 384 (by decide +kernel))))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_12 2954 1042) (Block.part data16_13 0 3658))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 2954 1042 (by decide +kernel)) (Block.ok.part holds16_13 0 3658 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_11 2298 1699) (Block.part data16_12 0 2954))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 2298 1699 (by decide +kernel)) (Block.ok.part holds16_12 0 2954 (by decide +kernel)))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_10 1801 2195) (Block.part data16_11 0 2298))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 1801 2195 (by decide +kernel)) (Block.ok.part holds16_11 0 2298 (by decide +kernel)))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_9 1296 2701) (Block.part data16_10 0 1801))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 1296 2701 (by decide +kernel)) (Block.ok.part holds16_10 0 1801 (by decide +kernel)))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_8 765 3231) (Block.part data16_9 0 1296))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 765 3231 (by decide +kernel)) (Block.ok.part holds16_9 0 1296 (by decide +kernel)))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 42 3955) (Block.part data16_8 0 765))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 42 3955 (by decide +kernel)) (Block.ok.part holds16_8 0 765 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 3432 565) (Block.add data16_6 (Block.part data16_7 0 42)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3432 565 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 42 (by decide +kernel))))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 2765 1231) (Block.part data16_5 0 3432))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 2765 1231 (by decide +kernel)) (Block.ok.part holds16_5 0 3432 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 2150 1847) (Block.part data16_4 0 2765))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 2150 1847 (by decide +kernel)) (Block.ok.part holds16_4 0 2765 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 1558 2438) (Block.part data16_3 0 2150))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 1558 2438 (by decide +kernel)) (Block.ok.part holds16_3 0 2150 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 888 3109) (Block.part data16_2 0 1558))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 888 3109 (by decide +kernel)) (Block.ok.part holds16_2 0 1558 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 888))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 888 (by decide +kernel)))

theorem holds14_28 : Block.ok 20 data14_28 :=
  Block.pass (b := (Block.add (Block.part data15_34 2719 1292) data15_35)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_34 2719 1292 (by decide +kernel)) holds15_35)

theorem holds14_27 : Block.ok 20 data14_27 :=
  Block.pass (b := (Block.add (Block.part data15_33 1518 2493) (Block.part data15_34 0 2719))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_33 1518 2493 (by decide +kernel)) (Block.ok.part holds15_34 0 2719 (by decide +kernel)))

theorem holds14_26 : Block.ok 20 data14_26 :=
  Block.pass (b := (Block.add (Block.part data15_32 409 3602) (Block.part data15_33 0 1518))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_32 409 3602 (by decide +kernel)) (Block.ok.part holds15_33 0 1518 (by decide +kernel)))

theorem holds14_25 : Block.ok 20 data14_25 :=
  Block.pass (b := (Block.add (Block.part data15_30 3370 641) (Block.add data15_31 (Block.part data15_32 0 409)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_30 3370 641 (by decide +kernel)) (Block.ok.add holds15_31 (Block.ok.part holds15_32 0 409 (by decide +kernel))))

theorem holds14_24 : Block.ok 20 data14_24 :=
  Block.pass (b := (Block.add (Block.part data15_29 2200 1811) (Block.part data15_30 0 3370))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_29 2200 1811 (by decide +kernel)) (Block.ok.part holds15_30 0 3370 (by decide +kernel)))

theorem holds14_23 : Block.ok 20 data14_23 :=
  Block.pass (b := (Block.add (Block.part data15_28 1038 2972) (Block.part data15_29 0 2200))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_28 1038 2972 (by decide +kernel)) (Block.ok.part holds15_29 0 2200 (by decide +kernel)))

theorem holds14_22 : Block.ok 20 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_26 3945 66) (Block.add data15_27 (Block.part data15_28 0 1038)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_26 3945 66 (by decide +kernel)) (Block.ok.add holds15_27 (Block.ok.part holds15_28 0 1038 (by decide +kernel))))

theorem holds14_21 : Block.ok 20 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_25 2823 1188) (Block.part data15_26 0 3945))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 2823 1188 (by decide +kernel)) (Block.ok.part holds15_26 0 3945 (by decide +kernel)))

theorem holds14_20 : Block.ok 20 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_24 1787 2224) (Block.part data15_25 0 2823))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 1787 2224 (by decide +kernel)) (Block.ok.part holds15_25 0 2823 (by decide +kernel)))

theorem holds14_19 : Block.ok 20 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_23 656 3355) (Block.part data15_24 0 1787))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 656 3355 (by decide +kernel)) (Block.ok.part holds15_24 0 1787 (by decide +kernel)))

theorem holds14_18 : Block.ok 20 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_21 3564 446) (Block.add data15_22 (Block.part data15_23 0 656)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 3564 446 (by decide +kernel)) (Block.ok.add holds15_22 (Block.ok.part holds15_23 0 656 (by decide +kernel))))

theorem holds14_17 : Block.ok 20 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_20 2464 1547) (Block.part data15_21 0 3564))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 2464 1547 (by decide +kernel)) (Block.ok.part holds15_21 0 3564 (by decide +kernel)))

theorem holds14_16 : Block.ok 20 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_19 1485 2526) (Block.part data15_20 0 2464))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 1485 2526 (by decide +kernel)) (Block.ok.part holds15_20 0 2464 (by decide +kernel)))

theorem holds14_15 : Block.ok 20 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_18 587 3424) (Block.part data15_19 0 1485))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 587 3424 (by decide +kernel)) (Block.ok.part holds15_19 0 1485 (by decide +kernel)))

theorem holds14_14 : Block.ok 20 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_16 3689 322) (Block.add data15_17 (Block.part data15_18 0 587)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 3689 322 (by decide +kernel)) (Block.ok.add holds15_17 (Block.ok.part holds15_18 0 587 (by decide +kernel))))

theorem holds14_13 : Block.ok 20 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_15 2729 1282) (Block.part data15_16 0 3689))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 2729 1282 (by decide +kernel)) (Block.ok.part holds15_16 0 3689 (by decide +kernel)))

theorem holds14_12 : Block.ok 20 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_14 1881 2129) (Block.part data15_15 0 2729))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 1881 2129 (by decide +kernel)) (Block.ok.part holds15_15 0 2729 (by decide +kernel)))

theorem holds14_11 : Block.ok 20 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_13 1140 2871) (Block.part data15_14 0 1881))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 1140 2871 (by decide +kernel)) (Block.ok.part holds15_14 0 1881 (by decide +kernel)))

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_12 315 3696) (Block.part data15_13 0 1140))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 315 3696 (by decide +kernel)) (Block.ok.part holds15_13 0 1140 (by decide +kernel)))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_10 3504 507) (Block.add data15_11 (Block.part data15_12 0 315)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 3504 507 (by decide +kernel)) (Block.ok.add holds15_11 (Block.ok.part holds15_12 0 315 (by decide +kernel))))

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 2563 1448) (Block.part data15_10 0 3504))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 2563 1448 (by decide +kernel)) (Block.ok.part holds15_10 0 3504 (by decide +kernel)))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 1669 2342) (Block.part data15_9 0 2563))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 1669 2342 (by decide +kernel)) (Block.ok.part holds15_9 0 2563 (by decide +kernel)))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 842 3168) (Block.part data15_8 0 1669))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 842 3168 (by decide +kernel)) (Block.ok.part holds15_8 0 1669 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_5 3937 74) (Block.add data15_6 (Block.part data15_7 0 842)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 3937 74 (by decide +kernel)) (Block.ok.add holds15_6 (Block.ok.part holds15_7 0 842 (by decide +kernel))))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 3055 956) (Block.part data15_5 0 3937))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 3055 956 (by decide +kernel)) (Block.ok.part holds15_5 0 3937 (by decide +kernel)))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 2147 1864) (Block.part data15_4 0 3055))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 2147 1864 (by decide +kernel)) (Block.ok.part holds15_4 0 3055 (by decide +kernel)))
