module

public import PeakReview.Proofs.Edge20S012.Part00041

/-! Terminal root 20. The kernel checks every transition on 164,873 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_26 : Block.ok 20 data14_26 :=
  Block.pass (b := (Block.add (Block.part data15_32 1285 2674) (Block.part data15_33 0 2500))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_32 1285 2674 (by decide +kernel)) (Block.ok.part holds15_33 0 2500 (by decide +kernel)))

theorem holds14_25 : Block.ok 20 data14_25 :=
  Block.pass (b := (Block.add (Block.part data15_31 62 3897) (Block.part data15_32 0 1285))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_31 62 3897 (by decide +kernel)) (Block.ok.part holds15_32 0 1285 (by decide +kernel)))

theorem holds14_24 : Block.ok 20 data14_24 :=
  Block.pass (b := (Block.add (Block.part data15_29 2798 1161) (Block.add data15_30 (Block.part data15_31 0 62)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_29 2798 1161 (by decide +kernel)) (Block.ok.add holds15_30 (Block.ok.part holds15_31 0 62 (by decide +kernel))))

theorem holds14_23 : Block.ok 20 data14_23 :=
  Block.pass (b := (Block.add (Block.part data15_28 1729 2230) (Block.part data15_29 0 2798))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_28 1729 2230 (by decide +kernel)) (Block.ok.part holds15_29 0 2798 (by decide +kernel)))

theorem holds14_22 : Block.ok 20 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_27 730 3229) (Block.part data15_28 0 1729))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_27 730 3229 (by decide +kernel)) (Block.ok.part holds15_28 0 1729 (by decide +kernel)))

theorem holds14_21 : Block.ok 20 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_25 3562 397) (Block.add data15_26 (Block.part data15_27 0 730)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 3562 397 (by decide +kernel)) (Block.ok.add holds15_26 (Block.ok.part holds15_27 0 730 (by decide +kernel))))

theorem holds14_20 : Block.ok 20 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_24 2395 1564) (Block.part data15_25 0 3562))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 2395 1564 (by decide +kernel)) (Block.ok.part holds15_25 0 3562 (by decide +kernel)))

theorem holds14_19 : Block.ok 20 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_23 1296 2663) (Block.part data15_24 0 2395))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 1296 2663 (by decide +kernel)) (Block.ok.part holds15_24 0 2395 (by decide +kernel)))

theorem holds14_18 : Block.ok 20 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_22 272 3687) (Block.part data15_23 0 1296))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 272 3687 (by decide +kernel)) (Block.ok.part holds15_23 0 1296 (by decide +kernel)))

theorem holds14_17 : Block.ok 20 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_20 3382 577) (Block.add data15_21 (Block.part data15_22 0 272)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 3382 577 (by decide +kernel)) (Block.ok.add holds15_21 (Block.ok.part holds15_22 0 272 (by decide +kernel))))

theorem holds14_16 : Block.ok 20 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_19 2584 1375) (Block.part data15_20 0 3382))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 2584 1375 (by decide +kernel)) (Block.ok.part holds15_20 0 3382 (by decide +kernel)))

theorem holds14_15 : Block.ok 20 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_18 1815 2144) (Block.part data15_19 0 2584))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 1815 2144 (by decide +kernel)) (Block.ok.part holds15_19 0 2584 (by decide +kernel)))

theorem holds14_14 : Block.ok 20 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_17 895 3065) (Block.part data15_18 0 1815))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 895 3065 (by decide +kernel)) (Block.ok.part holds15_18 0 1815 (by decide +kernel)))

theorem holds14_13 : Block.ok 20 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_16 181 3778) (Block.part data15_17 0 895))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 181 3778 (by decide +kernel)) (Block.ok.part holds15_17 0 895 (by decide +kernel)))

theorem holds14_12 : Block.ok 20 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_14 3229 730) (Block.add data15_15 (Block.part data15_16 0 181)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 3229 730 (by decide +kernel)) (Block.ok.add holds15_15 (Block.ok.part holds15_16 0 181 (by decide +kernel))))

theorem holds14_11 : Block.ok 20 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_13 2427 1532) (Block.part data15_14 0 3229))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 2427 1532 (by decide +kernel)) (Block.ok.part holds15_14 0 3229 (by decide +kernel)))

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_12 1512 2447) (Block.part data15_13 0 2427))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 1512 2447 (by decide +kernel)) (Block.ok.part holds15_13 0 2427 (by decide +kernel)))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_11 548 3411) (Block.part data15_12 0 1512))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 548 3411 (by decide +kernel)) (Block.ok.part holds15_12 0 1512 (by decide +kernel)))

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 3559 400) (Block.add data15_10 (Block.part data15_11 0 548)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 3559 400 (by decide +kernel)) (Block.ok.add holds15_10 (Block.ok.part holds15_11 0 548 (by decide +kernel))))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 2760 1199) (Block.part data15_9 0 3559))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 2760 1199 (by decide +kernel)) (Block.ok.part holds15_9 0 3559 (by decide +kernel)))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 1885 2074) (Block.part data15_8 0 2760))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 1885 2074 (by decide +kernel)) (Block.ok.part holds15_8 0 2760 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 924 3035) (Block.part data15_7 0 1885))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 924 3035 (by decide +kernel)) (Block.ok.part holds15_7 0 1885 (by decide +kernel)))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 3932 27) (Block.add data15_5 (Block.part data15_6 0 924)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 3932 27 (by decide +kernel)) (Block.ok.add holds15_5 (Block.ok.part holds15_6 0 924 (by decide +kernel))))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 3005 954) (Block.part data15_4 0 3932))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 3005 954 (by decide +kernel)) (Block.ok.part holds15_4 0 3932 (by decide +kernel)))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 1991 1968) (Block.part data15_3 0 3005))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 1991 1968 (by decide +kernel)) (Block.ok.part holds15_3 0 3005 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 947 3012) (Block.part data15_2 0 1991))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 947 3012 (by decide +kernel)) (Block.ok.part holds15_2 0 1991 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 947))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 947 (by decide +kernel)))

theorem holds13_21 : Block.ok 20 data13_21 :=
  Block.pass (b := (Block.add (Block.part data14_26 3033 931) data14_27)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_26 3033 931 (by decide +kernel)) holds14_27)

theorem holds13_20 : Block.ok 20 data13_20 :=
  Block.pass (b := (Block.add (Block.part data14_25 1923 2041) (Block.part data14_26 0 3033))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_25 1923 2041 (by decide +kernel)) (Block.ok.part holds14_26 0 3033 (by decide +kernel)))

theorem holds13_19 : Block.ok 20 data13_19 :=
  Block.pass (b := (Block.add (Block.part data14_24 827 3136) (Block.part data14_25 0 1923))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_24 827 3136 (by decide +kernel)) (Block.ok.part holds14_25 0 1923 (by decide +kernel)))

theorem holds13_18 : Block.ok 20 data13_18 :=
  Block.pass (b := (Block.add (Block.part data14_22 3707 257) (Block.add data14_23 (Block.part data14_24 0 827)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_22 3707 257 (by decide +kernel)) (Block.ok.add holds14_23 (Block.ok.part holds14_24 0 827 (by decide +kernel))))

theorem holds13_17 : Block.ok 20 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_21 2653 1311) (Block.part data14_22 0 3707))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 2653 1311 (by decide +kernel)) (Block.ok.part holds14_22 0 3707 (by decide +kernel)))

theorem holds13_16 : Block.ok 20 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_20 1460 2503) (Block.part data14_21 0 2653))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 1460 2503 (by decide +kernel)) (Block.ok.part holds14_21 0 2653 (by decide +kernel)))

theorem holds13_15 : Block.ok 20 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_19 317 3647) (Block.part data14_20 0 1460))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 317 3647 (by decide +kernel)) (Block.ok.part holds14_20 0 1460 (by decide +kernel)))

theorem holds13_14 : Block.ok 20 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_17 3099 865) (Block.add data14_18 (Block.part data14_19 0 317)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 3099 865 (by decide +kernel)) (Block.ok.add holds14_18 (Block.ok.part holds14_19 0 317 (by decide +kernel))))

theorem holds13_13 : Block.ok 20 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_16 1967 1996) (Block.part data14_17 0 3099))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 1967 1996 (by decide +kernel)) (Block.ok.part holds14_17 0 3099 (by decide +kernel)))

theorem holds13_12 : Block.ok 20 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_15 910 3054) (Block.part data14_16 0 1967))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 910 3054 (by decide +kernel)) (Block.ok.part holds14_16 0 1967 (by decide +kernel)))

theorem holds13_11 : Block.ok 20 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_13 3904 60) (Block.add data14_14 (Block.part data14_15 0 910)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 3904 60 (by decide +kernel)) (Block.ok.add holds14_14 (Block.ok.part holds14_15 0 910 (by decide +kernel))))

theorem holds13_10 : Block.ok 20 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_12 2983 980) (Block.part data14_13 0 3904))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 2983 980 (by decide +kernel)) (Block.ok.part holds14_13 0 3904 (by decide +kernel)))

theorem holds13_9 : Block.ok 20 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_11 2078 1886) (Block.part data14_12 0 2983))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 2078 1886 (by decide +kernel)) (Block.ok.part holds14_12 0 2983 (by decide +kernel)))

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 1059 2905) (Block.part data14_11 0 2078))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 1059 2905 (by decide +kernel)) (Block.ok.part holds14_11 0 2078 (by decide +kernel)))

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 3935 28) (Block.add data14_9 (Block.part data14_10 0 1059)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 3935 28 (by decide +kernel)) (Block.ok.add holds14_9 (Block.ok.part holds14_10 0 1059 (by decide +kernel))))
