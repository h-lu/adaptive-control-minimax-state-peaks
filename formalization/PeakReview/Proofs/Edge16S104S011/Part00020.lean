module

public import PeakReview.Proofs.Edge16S104S011.Part00013

/-! Terminal root 16. The kernel checks every transition on 166,894 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.part data9_4 522 2830)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 522 2830 (by decide +kernel))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 1668 2207) (Block.part data9_4 0 522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1668 2207 (by decide +kernel)) (Block.ok.part holds9_4 0 522 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 2810 1065) (Block.part data9_3 0 1668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2810 1065 (by decide +kernel)) (Block.ok.part holds9_3 0 1668 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_2 149 2661)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 149 2661 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 1388 2487) (Block.part data9_2 0 149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1388 2487 (by decide +kernel)) (Block.ok.part holds9_2 0 149 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2610 1265) (Block.part data9_1 0 1388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2610 1265 (by decide +kernel)) (Block.ok.part holds9_1 0 1388 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2610)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2610 (by decide +kernel))

theorem holds7_34 : Block.ok 16 data7_34 :=
  Block.pass (b := (Block.part data8_32 67 3846)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_32 67 3846 (by decide +kernel))

theorem holds7_33 : Block.ok 16 data7_33 :=
  Block.pass (b := (Block.add (Block.part data8_31 72 3841) (Block.part data8_32 0 67))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_31 72 3841 (by decide +kernel)) (Block.ok.part holds8_32 0 67 (by decide +kernel)))

theorem holds7_32 : Block.ok 16 data7_32 :=
  Block.pass (b := (Block.add (Block.part data8_30 330 3582) (Block.part data8_31 0 72))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_30 330 3582 (by decide +kernel)) (Block.ok.part holds8_31 0 72 (by decide +kernel)))

theorem holds7_31 : Block.ok 16 data7_31 :=
  Block.pass (b := (Block.add (Block.part data8_29 617 3296) (Block.part data8_30 0 330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_29 617 3296 (by decide +kernel)) (Block.ok.part holds8_30 0 330 (by decide +kernel)))

theorem holds7_30 : Block.ok 16 data7_30 :=
  Block.pass (b := (Block.add (Block.part data8_28 899 3014) (Block.part data8_29 0 617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_28 899 3014 (by decide +kernel)) (Block.ok.part holds8_29 0 617 (by decide +kernel)))

theorem holds7_29 : Block.ok 16 data7_29 :=
  Block.pass (b := (Block.add (Block.part data8_27 1137 2775) (Block.part data8_28 0 899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_27 1137 2775 (by decide +kernel)) (Block.ok.part holds8_28 0 899 (by decide +kernel)))

theorem holds7_28 : Block.ok 16 data7_28 :=
  Block.pass (b := (Block.add (Block.part data8_26 1257 2656) (Block.part data8_27 0 1137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_26 1257 2656 (by decide +kernel)) (Block.ok.part holds8_27 0 1137 (by decide +kernel)))

theorem holds7_27 : Block.ok 16 data7_27 :=
  Block.pass (b := (Block.add (Block.part data8_25 1413 2500) (Block.part data8_26 0 1257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_25 1413 2500 (by decide +kernel)) (Block.ok.part holds8_26 0 1257 (by decide +kernel)))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.add (Block.part data8_24 1680 2232) (Block.part data8_25 0 1413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_24 1680 2232 (by decide +kernel)) (Block.ok.part holds8_25 0 1413 (by decide +kernel)))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_23 1856 2057) (Block.part data8_24 0 1680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 1856 2057 (by decide +kernel)) (Block.ok.part holds8_24 0 1680 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_22 1930 1982) (Block.part data8_23 0 1856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 1930 1982 (by decide +kernel)) (Block.ok.part holds8_23 0 1856 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_21 2006 1907) (Block.part data8_22 0 1930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 2006 1907 (by decide +kernel)) (Block.ok.part holds8_22 0 1930 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_20 2109 1804) (Block.part data8_21 0 2006))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 2109 1804 (by decide +kernel)) (Block.ok.part holds8_21 0 2006 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_19 2140 1772) (Block.part data8_20 0 2109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 2140 1772 (by decide +kernel)) (Block.ok.part holds8_20 0 2109 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_18 2274 1639) (Block.part data8_19 0 2140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 2274 1639 (by decide +kernel)) (Block.ok.part holds8_19 0 2140 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_17 2329 1584) (Block.part data8_18 0 2274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 2329 1584 (by decide +kernel)) (Block.ok.part holds8_18 0 2274 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_16 2506 1406) (Block.part data8_17 0 2329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 2506 1406 (by decide +kernel)) (Block.ok.part holds8_17 0 2329 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_15 2662 1251) (Block.part data8_16 0 2506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 2662 1251 (by decide +kernel)) (Block.ok.part holds8_16 0 2506 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_14 2779 1134) (Block.part data8_15 0 2662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 2779 1134 (by decide +kernel)) (Block.ok.part holds8_15 0 2662 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_13 2960 952) (Block.part data8_14 0 2779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 2960 952 (by decide +kernel)) (Block.ok.part holds8_14 0 2779 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_12 3132 781) (Block.part data8_13 0 2960))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 3132 781 (by decide +kernel)) (Block.ok.part holds8_13 0 2960 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_11 3288 624) (Block.part data8_12 0 3132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 3288 624 (by decide +kernel)) (Block.ok.part holds8_12 0 3132 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_10 3484 429) (Block.part data8_11 0 3288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 3484 429 (by decide +kernel)) (Block.ok.part holds8_11 0 3288 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_9 3803 110) (Block.part data8_10 0 3484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 3803 110 (by decide +kernel)) (Block.ok.part holds8_10 0 3484 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.part data8_9 181 3622)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_9 181 3622 (by decide +kernel))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_8 433 3479) (Block.part data8_9 0 181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 433 3479 (by decide +kernel)) (Block.ok.part holds8_9 0 181 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_7 783 3130) (Block.part data8_8 0 433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 783 3130 (by decide +kernel)) (Block.ok.part holds8_8 0 433 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_6 1053 2860) (Block.part data8_7 0 783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 1053 2860 (by decide +kernel)) (Block.ok.part holds8_7 0 783 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_5 1428 2484) (Block.part data8_6 0 1053))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 1428 2484 (by decide +kernel)) (Block.ok.part holds8_6 0 1053 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_4 1732 2181) (Block.part data8_5 0 1428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1732 2181 (by decide +kernel)) (Block.ok.part holds8_5 0 1428 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 2057 1856) (Block.part data8_4 0 1732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2057 1856 (by decide +kernel)) (Block.ok.part holds8_4 0 1732 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 2542 1370) (Block.part data8_3 0 2057))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2542 1370 (by decide +kernel)) (Block.ok.part holds8_3 0 2057 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 2875 1038) (Block.part data8_2 0 2542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2875 1038 (by decide +kernel)) (Block.ok.part holds8_2 0 2542 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3334 578) (Block.part data8_1 0 2875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3334 578 (by decide +kernel)) (Block.ok.part holds8_1 0 2875 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3334)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3334 (by decide +kernel))
