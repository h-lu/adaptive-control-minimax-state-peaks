module

public import PeakReview.Proofs.Edge16S093.Part00020

/-! Terminal root 16. The kernel checks every transition on 165,270 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S093
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_31 : Block.ok 16 data24_31 :=
  Block.pass (b := (Block.add (Block.part data25_30 2699 1293) (Block.part data25_31 0 3455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_30 2699 1293 (by decide +kernel)) (Block.ok.part holds25_31 0 3455 (by decide +kernel)))

theorem holds24_30 : Block.ok 16 data24_30 :=
  Block.pass (b := (Block.add (Block.part data25_29 2006 1985) (Block.part data25_30 0 2699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_29 2006 1985 (by decide +kernel)) (Block.ok.part holds25_30 0 2699 (by decide +kernel)))

theorem holds24_29 : Block.ok 16 data24_29 :=
  Block.pass (b := (Block.add (Block.part data25_28 1428 2564) (Block.part data25_29 0 2006))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_28 1428 2564 (by decide +kernel)) (Block.ok.part holds25_29 0 2006 (by decide +kernel)))

theorem holds24_28 : Block.ok 16 data24_28 :=
  Block.pass (b := (Block.add (Block.part data25_27 705 3287) (Block.part data25_28 0 1428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_27 705 3287 (by decide +kernel)) (Block.ok.part holds25_28 0 1428 (by decide +kernel)))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part data25_26 96 3895) (Block.part data25_27 0 705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_26 96 3895 (by decide +kernel)) (Block.ok.part holds25_27 0 705 (by decide +kernel)))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part data25_24 3423 568) (Block.add data25_25 (Block.part data25_26 0 96)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_24 3423 568 (by decide +kernel)) (Block.ok.add holds25_25 (Block.ok.part holds25_26 0 96 (by decide +kernel))))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part data25_23 2688 1304) (Block.part data25_24 0 3423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_23 2688 1304 (by decide +kernel)) (Block.ok.part holds25_24 0 3423 (by decide +kernel)))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part data25_22 1947 2045) (Block.part data25_23 0 2688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_22 1947 2045 (by decide +kernel)) (Block.ok.part holds25_23 0 2688 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_21 1299 2692) (Block.part data25_22 0 1947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_21 1299 2692 (by decide +kernel)) (Block.ok.part holds25_22 0 1947 (by decide +kernel)))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_20 631 3361) (Block.part data25_21 0 1299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_20 631 3361 (by decide +kernel)) (Block.ok.part holds25_21 0 1299 (by decide +kernel)))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_19 117 3875) (Block.part data25_20 0 631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 117 3875 (by decide +kernel)) (Block.ok.part holds25_20 0 631 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_17 3571 421) (Block.add data25_18 (Block.part data25_19 0 117)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_17 3571 421 (by decide +kernel)) (Block.ok.add holds25_18 (Block.ok.part holds25_19 0 117 (by decide +kernel))))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_16 3286 705) (Block.part data25_17 0 3571))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 3286 705 (by decide +kernel)) (Block.ok.part holds25_17 0 3571 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part data25_15 3165 827) (Block.part data25_16 0 3286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 3165 827 (by decide +kernel)) (Block.ok.part holds25_16 0 3286 (by decide +kernel)))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_14 3342 650) (Block.part data25_15 0 3165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 3342 650 (by decide +kernel)) (Block.ok.part holds25_15 0 3165 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_13 3750 241) (Block.part data25_14 0 3342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 3750 241 (by decide +kernel)) (Block.ok.part holds25_14 0 3342 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.part data25_13 70 3680)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_13 70 3680 (by decide +kernel))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_12 370 3622) (Block.part data25_13 0 70))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 370 3622 (by decide +kernel)) (Block.ok.part holds25_13 0 70 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_11 731 3261) (Block.part data25_12 0 370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 731 3261 (by decide +kernel)) (Block.ok.part holds25_12 0 370 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_10 820 3171) (Block.part data25_11 0 731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 820 3171 (by decide +kernel)) (Block.ok.part holds25_11 0 731 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_9 832 3160) (Block.part data25_10 0 820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 832 3160 (by decide +kernel)) (Block.ok.part holds25_10 0 820 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_8 985 3006) (Block.part data25_9 0 832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 985 3006 (by decide +kernel)) (Block.ok.part holds25_9 0 832 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_7 1369 2623) (Block.part data25_8 0 985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 1369 2623 (by decide +kernel)) (Block.ok.part holds25_8 0 985 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_6 1933 2059) (Block.part data25_7 0 1369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 1933 2059 (by decide +kernel)) (Block.ok.part holds25_7 0 1369 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_5 2466 1525) (Block.part data25_6 0 1933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 2466 1525 (by decide +kernel)) (Block.ok.part holds25_6 0 1933 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_4 2793 1199) (Block.part data25_5 0 2466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 2793 1199 (by decide +kernel)) (Block.ok.part holds25_5 0 2466 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_3 3230 762) (Block.part data25_4 0 2793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 3230 762 (by decide +kernel)) (Block.ok.part holds25_4 0 2793 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_2 3789 202) (Block.part data25_3 0 3230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 3789 202 (by decide +kernel)) (Block.ok.part holds25_3 0 3230 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.part data25_2 508 3281)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_2 508 3281 (by decide +kernel))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 1200 2792) (Block.part data25_2 0 508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 1200 2792 (by decide +kernel)) (Block.ok.part holds25_2 0 508 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 2456 1535) (Block.part data25_1 0 1200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2456 1535 (by decide +kernel)) (Block.ok.part holds25_1 0 1200 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 2456)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 2456 (by decide +kernel))

theorem holds23_36 : Block.ok 16 data23_36 :=
  Block.pass (b := (Block.add (Block.part data24_39 3031 905) data24_40)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_39 3031 905 (by decide +kernel)) holds24_40)

theorem holds23_35 : Block.ok 16 data23_35 :=
  Block.pass (b := (Block.add (Block.part data24_38 2161 1775) (Block.part data24_39 0 3031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_38 2161 1775 (by decide +kernel)) (Block.ok.part holds24_39 0 3031 (by decide +kernel)))

theorem holds23_34 : Block.ok 16 data23_34 :=
  Block.pass (b := (Block.add (Block.part data24_37 1000 2936) (Block.part data24_38 0 2161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_37 1000 2936 (by decide +kernel)) (Block.ok.part holds24_38 0 2161 (by decide +kernel)))

theorem holds23_33 : Block.ok 16 data23_33 :=
  Block.pass (b := (Block.add (Block.part data24_35 3816 120) (Block.add data24_36 (Block.part data24_37 0 1000)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_35 3816 120 (by decide +kernel)) (Block.ok.add holds24_36 (Block.ok.part holds24_37 0 1000 (by decide +kernel))))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.add (Block.part data24_34 2740 1196) (Block.part data24_35 0 3816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_34 2740 1196 (by decide +kernel)) (Block.ok.part holds24_35 0 3816 (by decide +kernel)))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part data24_33 1619 2317) (Block.part data24_34 0 2740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_33 1619 2317 (by decide +kernel)) (Block.ok.part holds24_34 0 2740 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part data24_32 562 3375) (Block.part data24_33 0 1619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_32 562 3375 (by decide +kernel)) (Block.ok.part holds24_33 0 1619 (by decide +kernel)))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part data24_30 3172 764) (Block.add data24_31 (Block.part data24_32 0 562)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_30 3172 764 (by decide +kernel)) (Block.ok.add holds24_31 (Block.ok.part holds24_32 0 562 (by decide +kernel))))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part data24_29 2081 1855) (Block.part data24_30 0 3172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_29 2081 1855 (by decide +kernel)) (Block.ok.part holds24_30 0 3172 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_28 1157 2780) (Block.part data24_29 0 2081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_28 1157 2780 (by decide +kernel)) (Block.ok.part holds24_29 0 2081 (by decide +kernel)))
