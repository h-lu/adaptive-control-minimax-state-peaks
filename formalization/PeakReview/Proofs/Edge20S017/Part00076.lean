module

public import PeakReview.Proofs.Edge20S017.Part00069

/-! Terminal root 20. The kernel checks every transition on 163,887 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_25 : Block.ok 20 data13_25 :=
  Block.pass (b := (Block.add (Block.part data14_32 3193 770) data14_33)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_32 3193 770 (by decide +kernel)) holds14_33)

theorem holds13_24 : Block.ok 20 data13_24 :=
  Block.pass (b := (Block.add (Block.part data14_31 2237 1726) (Block.part data14_32 0 3193))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_31 2237 1726 (by decide +kernel)) (Block.ok.part holds14_32 0 3193 (by decide +kernel)))

theorem holds13_23 : Block.ok 20 data13_23 :=
  Block.pass (b := (Block.add (Block.part data14_30 1224 2739) (Block.part data14_31 0 2237))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_30 1224 2739 (by decide +kernel)) (Block.ok.part holds14_31 0 2237 (by decide +kernel)))

theorem holds13_22 : Block.ok 20 data13_22 :=
  Block.pass (b := (Block.add (Block.part data14_29 100 3862) (Block.part data14_30 0 1224))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_29 100 3862 (by decide +kernel)) (Block.ok.part holds14_30 0 1224 (by decide +kernel)))

theorem holds13_21 : Block.ok 20 data13_21 :=
  Block.pass (b := (Block.add (Block.part data14_27 3054 909) (Block.add data14_28 (Block.part data14_29 0 100)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_27 3054 909 (by decide +kernel)) (Block.ok.add holds14_28 (Block.ok.part holds14_29 0 100 (by decide +kernel))))

theorem holds13_20 : Block.ok 20 data13_20 :=
  Block.pass (b := (Block.add (Block.part data14_26 1949 2014) (Block.part data14_27 0 3054))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_26 1949 2014 (by decide +kernel)) (Block.ok.part holds14_27 0 3054 (by decide +kernel)))

theorem holds13_19 : Block.ok 20 data13_19 :=
  Block.pass (b := (Block.add (Block.part data14_25 883 3079) (Block.part data14_26 0 1949))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_25 883 3079 (by decide +kernel)) (Block.ok.part holds14_26 0 1949 (by decide +kernel)))

theorem holds13_18 : Block.ok 20 data13_18 :=
  Block.pass (b := (Block.add (Block.part data14_23 3849 114) (Block.add data14_24 (Block.part data14_25 0 883)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_23 3849 114 (by decide +kernel)) (Block.ok.add holds14_24 (Block.ok.part holds14_25 0 883 (by decide +kernel))))

theorem holds13_17 : Block.ok 20 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_22 2916 1047) (Block.part data14_23 0 3849))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_22 2916 1047 (by decide +kernel)) (Block.ok.part holds14_23 0 3849 (by decide +kernel)))

theorem holds13_16 : Block.ok 20 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_21 1932 2030) (Block.part data14_22 0 2916))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 1932 2030 (by decide +kernel)) (Block.ok.part holds14_22 0 2916 (by decide +kernel)))

theorem holds13_15 : Block.ok 20 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_20 723 3240) (Block.part data14_21 0 1932))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 723 3240 (by decide +kernel)) (Block.ok.part holds14_21 0 1932 (by decide +kernel)))

theorem holds13_14 : Block.ok 20 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_18 3389 574) (Block.add data14_19 (Block.part data14_20 0 723)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 3389 574 (by decide +kernel)) (Block.ok.add holds14_19 (Block.ok.part holds14_20 0 723 (by decide +kernel))))

theorem holds13_13 : Block.ok 20 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_17 1976 1986) (Block.part data14_18 0 3389))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 1976 1986 (by decide +kernel)) (Block.ok.part holds14_18 0 3389 (by decide +kernel)))

theorem holds13_12 : Block.ok 20 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_16 621 3342) (Block.part data14_17 0 1976))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 621 3342 (by decide +kernel)) (Block.ok.part holds14_17 0 1976 (by decide +kernel)))

theorem holds13_11 : Block.ok 20 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_14 3374 589) (Block.add data14_15 (Block.part data14_16 0 621)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 3374 589 (by decide +kernel)) (Block.ok.add holds14_15 (Block.ok.part holds14_16 0 621 (by decide +kernel))))

theorem holds13_10 : Block.ok 20 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_13 2141 1822) (Block.part data14_14 0 3374))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 2141 1822 (by decide +kernel)) (Block.ok.part holds14_14 0 3374 (by decide +kernel)))

theorem holds13_9 : Block.ok 20 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_12 767 3195) (Block.part data14_13 0 2141))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 767 3195 (by decide +kernel)) (Block.ok.part holds14_13 0 2141 (by decide +kernel)))

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 3432 531) (Block.add data14_11 (Block.part data14_12 0 767)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 3432 531 (by decide +kernel)) (Block.ok.add holds14_11 (Block.ok.part holds14_12 0 767 (by decide +kernel))))

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 2077 1886) (Block.part data14_10 0 3432))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 2077 1886 (by decide +kernel)) (Block.ok.part holds14_10 0 3432 (by decide +kernel)))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_8 757 3205) (Block.part data14_9 0 2077))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 757 3205 (by decide +kernel)) (Block.ok.part holds14_9 0 2077 (by decide +kernel)))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 3336 627) (Block.add data14_7 (Block.part data14_8 0 757)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 3336 627 (by decide +kernel)) (Block.ok.add holds14_7 (Block.ok.part holds14_8 0 757 (by decide +kernel))))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 1926 2037) (Block.part data14_6 0 3336))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 1926 2037 (by decide +kernel)) (Block.ok.part holds14_6 0 3336 (by decide +kernel)))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_4 551 3411) (Block.part data14_5 0 1926))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 551 3411 (by decide +kernel)) (Block.ok.part holds14_5 0 1926 (by decide +kernel)))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 3055 908) (Block.add data14_3 (Block.part data14_4 0 551)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 3055 908 (by decide +kernel)) (Block.ok.add holds14_3 (Block.ok.part holds14_4 0 551 (by decide +kernel))))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1511 2452) (Block.part data14_2 0 3055))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1511 2452 (by decide +kernel)) (Block.ok.part holds14_2 0 3055 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1511))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1511 (by decide +kernel)))

theorem holds12_20 : Block.ok 20 data12_20 :=
  Block.pass (b := (Block.add (Block.part data13_24 3509 430) data13_25)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_24 3509 430 (by decide +kernel)) holds13_25)

theorem holds12_19 : Block.ok 20 data12_19 :=
  Block.pass (b := (Block.add (Block.part data13_23 2944 995) (Block.part data13_24 0 3509))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_23 2944 995 (by decide +kernel)) (Block.ok.part holds13_24 0 3509 (by decide +kernel)))

theorem holds12_18 : Block.ok 20 data12_18 :=
  Block.pass (b := (Block.add (Block.part data13_22 2197 1742) (Block.part data13_23 0 2944))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_22 2197 1742 (by decide +kernel)) (Block.ok.part holds13_23 0 2944 (by decide +kernel)))

theorem holds12_17 : Block.ok 20 data12_17 :=
  Block.pass (b := (Block.add (Block.part data13_21 1495 2444) (Block.part data13_22 0 2197))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_21 1495 2444 (by decide +kernel)) (Block.ok.part holds13_22 0 2197 (by decide +kernel)))

theorem holds12_16 : Block.ok 20 data12_16 :=
  Block.pass (b := (Block.add (Block.part data13_20 641 3299) (Block.part data13_21 0 1495))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_20 641 3299 (by decide +kernel)) (Block.ok.part holds13_21 0 1495 (by decide +kernel)))

theorem holds12_15 : Block.ok 20 data12_15 :=
  Block.pass (b := (Block.add (Block.part data13_18 3790 149) (Block.add data13_19 (Block.part data13_20 0 641)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_18 3790 149 (by decide +kernel)) (Block.ok.add holds13_19 (Block.ok.part holds13_20 0 641 (by decide +kernel))))

theorem holds12_14 : Block.ok 20 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_17 3107 832) (Block.part data13_18 0 3790))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_17 3107 832 (by decide +kernel)) (Block.ok.part holds13_18 0 3790 (by decide +kernel)))

theorem holds12_13 : Block.ok 20 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_16 2369 1570) (Block.part data13_17 0 3107))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 2369 1570 (by decide +kernel)) (Block.ok.part holds13_17 0 3107 (by decide +kernel)))

theorem holds12_12 : Block.ok 20 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_15 1600 2340) (Block.part data13_16 0 2369))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 1600 2340 (by decide +kernel)) (Block.ok.part holds13_16 0 2369 (by decide +kernel)))

theorem holds12_11 : Block.ok 20 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_14 630 3309) (Block.part data13_15 0 1600))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 630 3309 (by decide +kernel)) (Block.ok.part holds13_15 0 1600 (by decide +kernel)))

theorem holds12_10 : Block.ok 20 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_12 3696 243) (Block.add data13_13 (Block.part data13_14 0 630)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 3696 243 (by decide +kernel)) (Block.ok.add holds13_13 (Block.ok.part holds13_14 0 630 (by decide +kernel))))

theorem holds12_9 : Block.ok 20 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_11 2628 1311) (Block.part data13_12 0 3696))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 2628 1311 (by decide +kernel)) (Block.ok.part holds13_12 0 3696 (by decide +kernel)))

theorem holds12_8 : Block.ok 20 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_10 1605 2335) (Block.part data13_11 0 2628))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 1605 2335 (by decide +kernel)) (Block.ok.part holds13_11 0 2628 (by decide +kernel)))

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_9 502 3437) (Block.part data13_10 0 1605))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 502 3437 (by decide +kernel)) (Block.ok.part holds13_10 0 1605 (by decide +kernel)))

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 3320 619) (Block.add data13_8 (Block.part data13_9 0 502)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 3320 619 (by decide +kernel)) (Block.ok.add holds13_8 (Block.ok.part holds13_9 0 502 (by decide +kernel))))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_6 2180 1759) (Block.part data13_7 0 3320))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 2180 1759 (by decide +kernel)) (Block.ok.part holds13_7 0 3320 (by decide +kernel)))
