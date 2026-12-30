module

public import PeakReview.Proofs.Edge20S014.Part00062

/-! Terminal root 20. The kernel checks every transition on 165,971 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 622 3389) (Block.part data14_6 0 1869))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 622 3389 (by decide +kernel)) (Block.ok.part holds14_6 0 1869 (by decide +kernel)))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 3478 533) (Block.add data14_4 (Block.part data14_5 0 622)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 3478 533 (by decide +kernel)) (Block.ok.add holds14_4 (Block.ok.part holds14_5 0 622 (by decide +kernel))))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2302 1709) (Block.part data14_3 0 3478))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2302 1709 (by decide +kernel)) (Block.ok.part holds14_3 0 3478 (by decide +kernel)))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1082 2929) (Block.part data14_2 0 2302))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1082 2929 (by decide +kernel)) (Block.ok.part holds14_2 0 2302 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1082))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1082 (by decide +kernel)))

theorem holds12_29 : Block.ok 20 data12_29 :=
  Block.pass (b := (Block.add (Block.part data13_36 3228 739) data13_37)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_36 3228 739 (by decide +kernel)) holds13_37)

theorem holds12_28 : Block.ok 20 data12_28 :=
  Block.pass (b := (Block.add (Block.part data13_35 2277 1691) (Block.part data13_36 0 3228))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_35 2277 1691 (by decide +kernel)) (Block.ok.part holds13_36 0 3228 (by decide +kernel)))

theorem holds12_27 : Block.ok 20 data12_27 :=
  Block.pass (b := (Block.add (Block.part data13_34 1307 2660) (Block.part data13_35 0 2277))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_34 1307 2660 (by decide +kernel)) (Block.ok.part holds13_35 0 2277 (by decide +kernel)))

theorem holds12_26 : Block.ok 20 data12_26 :=
  Block.pass (b := (Block.add (Block.part data13_33 352 3615) (Block.part data13_34 0 1307))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_33 352 3615 (by decide +kernel)) (Block.ok.part holds13_34 0 1307 (by decide +kernel)))

theorem holds12_25 : Block.ok 20 data12_25 :=
  Block.pass (b := (Block.add (Block.part data13_31 3197 770) (Block.add data13_32 (Block.part data13_33 0 352)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_31 3197 770 (by decide +kernel)) (Block.ok.add holds13_32 (Block.ok.part holds13_33 0 352 (by decide +kernel))))

theorem holds12_24 : Block.ok 20 data12_24 :=
  Block.pass (b := (Block.add (Block.part data13_30 2139 1829) (Block.part data13_31 0 3197))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_30 2139 1829 (by decide +kernel)) (Block.ok.part holds13_31 0 3197 (by decide +kernel)))

theorem holds12_23 : Block.ok 20 data12_23 :=
  Block.pass (b := (Block.add (Block.part data13_29 1206 2761) (Block.part data13_30 0 2139))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_29 1206 2761 (by decide +kernel)) (Block.ok.part holds13_30 0 2139 (by decide +kernel)))

theorem holds12_22 : Block.ok 20 data12_22 :=
  Block.pass (b := (Block.add (Block.part data13_28 162 3805) (Block.part data13_29 0 1206))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_28 162 3805 (by decide +kernel)) (Block.ok.part holds13_29 0 1206 (by decide +kernel)))

theorem holds12_21 : Block.ok 20 data12_21 :=
  Block.pass (b := (Block.add (Block.part data13_26 3070 897) (Block.add data13_27 (Block.part data13_28 0 162)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_26 3070 897 (by decide +kernel)) (Block.ok.add holds13_27 (Block.ok.part holds13_28 0 162 (by decide +kernel))))

theorem holds12_20 : Block.ok 20 data12_20 :=
  Block.pass (b := (Block.add (Block.part data13_25 2032 1936) (Block.part data13_26 0 3070))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_25 2032 1936 (by decide +kernel)) (Block.ok.part holds13_26 0 3070 (by decide +kernel)))

theorem holds12_19 : Block.ok 20 data12_19 :=
  Block.pass (b := (Block.add (Block.part data13_24 1002 2965) (Block.part data13_25 0 2032))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_24 1002 2965 (by decide +kernel)) (Block.ok.part holds13_25 0 2032 (by decide +kernel)))

theorem holds12_18 : Block.ok 20 data12_18 :=
  Block.pass (b := (Block.add (Block.part data13_22 3739 229) (Block.add data13_23 (Block.part data13_24 0 1002)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_22 3739 229 (by decide +kernel)) (Block.ok.add holds13_23 (Block.ok.part holds13_24 0 1002 (by decide +kernel))))

theorem holds12_17 : Block.ok 20 data12_17 :=
  Block.pass (b := (Block.add (Block.part data13_21 2627 1340) (Block.part data13_22 0 3739))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_21 2627 1340 (by decide +kernel)) (Block.ok.part holds13_22 0 3739 (by decide +kernel)))

theorem holds12_16 : Block.ok 20 data12_16 :=
  Block.pass (b := (Block.add (Block.part data13_20 1603 2365) (Block.part data13_21 0 2627))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_20 1603 2365 (by decide +kernel)) (Block.ok.part holds13_21 0 2627 (by decide +kernel)))

theorem holds12_15 : Block.ok 20 data12_15 :=
  Block.pass (b := (Block.add (Block.part data13_19 589 3378) (Block.part data13_20 0 1603))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_19 589 3378 (by decide +kernel)) (Block.ok.part holds13_20 0 1603 (by decide +kernel)))

theorem holds12_14 : Block.ok 20 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_17 3606 362) (Block.add data13_18 (Block.part data13_19 0 589)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_17 3606 362 (by decide +kernel)) (Block.ok.add holds13_18 (Block.ok.part holds13_19 0 589 (by decide +kernel))))

theorem holds12_13 : Block.ok 20 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_16 2586 1381) (Block.part data13_17 0 3606))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 2586 1381 (by decide +kernel)) (Block.ok.part holds13_17 0 3606 (by decide +kernel)))

theorem holds12_12 : Block.ok 20 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_15 1451 2517) (Block.part data13_16 0 2586))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 1451 2517 (by decide +kernel)) (Block.ok.part holds13_16 0 2586 (by decide +kernel)))

theorem holds12_11 : Block.ok 20 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_14 175 3792) (Block.part data13_15 0 1451))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 175 3792 (by decide +kernel)) (Block.ok.part holds13_15 0 1451 (by decide +kernel)))

theorem holds12_10 : Block.ok 20 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_12 2879 1089) (Block.add data13_13 (Block.part data13_14 0 175)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 2879 1089 (by decide +kernel)) (Block.ok.add holds13_13 (Block.ok.part holds13_14 0 175 (by decide +kernel))))

theorem holds12_9 : Block.ok 20 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_11 1665 2302) (Block.part data13_12 0 2879))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 1665 2302 (by decide +kernel)) (Block.ok.part holds13_12 0 2879 (by decide +kernel)))

theorem holds12_8 : Block.ok 20 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_10 467 3501) (Block.part data13_11 0 1665))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 467 3501 (by decide +kernel)) (Block.ok.part holds13_11 0 1665 (by decide +kernel)))

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 3421 546) (Block.add data13_9 (Block.part data13_10 0 467)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 3421 546 (by decide +kernel)) (Block.ok.add holds13_9 (Block.ok.part holds13_10 0 467 (by decide +kernel))))

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 2471 1497) (Block.part data13_8 0 3421))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 2471 1497 (by decide +kernel)) (Block.ok.part holds13_8 0 3421 (by decide +kernel)))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_6 1486 2481) (Block.part data13_7 0 2471))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 1486 2481 (by decide +kernel)) (Block.ok.part holds13_7 0 2471 (by decide +kernel)))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_5 464 3504) (Block.part data13_6 0 1486))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 464 3504 (by decide +kernel)) (Block.ok.part holds13_6 0 1486 (by decide +kernel)))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 3357 610) (Block.add data13_4 (Block.part data13_5 0 464)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 3357 610 (by decide +kernel)) (Block.ok.add holds13_4 (Block.ok.part holds13_5 0 464 (by decide +kernel))))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 2289 1679) (Block.part data13_3 0 3357))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 2289 1679 (by decide +kernel)) (Block.ok.part holds13_3 0 3357 (by decide +kernel)))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 1154 2813) (Block.part data13_2 0 2289))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 1154 2813 (by decide +kernel)) (Block.ok.part holds13_2 0 2289 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 1154))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 1154 (by decide +kernel)))

theorem holds11_25 : Block.ok 20 data11_25 :=
  Block.pass (b := (Block.add (Block.part data12_28 3639 302) data12_29)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_28 3639 302 (by decide +kernel)) holds12_29)

theorem holds11_24 : Block.ok 20 data11_24 :=
  Block.pass (b := (Block.add (Block.part data12_27 3310 630) (Block.part data12_28 0 3639))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_27 3310 630 (by decide +kernel)) (Block.ok.part holds12_28 0 3639 (by decide +kernel)))

theorem holds11_23 : Block.ok 20 data11_23 :=
  Block.pass (b := (Block.add (Block.part data12_26 2783 1158) (Block.part data12_27 0 3310))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_26 2783 1158 (by decide +kernel)) (Block.ok.part holds12_27 0 3310 (by decide +kernel)))

theorem holds11_22 : Block.ok 20 data11_22 :=
  Block.pass (b := (Block.add (Block.part data12_25 2206 1734) (Block.part data12_26 0 2783))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_25 2206 1734 (by decide +kernel)) (Block.ok.part holds12_26 0 2783 (by decide +kernel)))

theorem holds11_21 : Block.ok 20 data11_21 :=
  Block.pass (b := (Block.add (Block.part data12_24 1680 2261) (Block.part data12_25 0 2206))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_24 1680 2261 (by decide +kernel)) (Block.ok.part holds12_25 0 2206 (by decide +kernel)))

theorem holds11_20 : Block.ok 20 data11_20 :=
  Block.pass (b := (Block.add (Block.part data12_23 1211 2729) (Block.part data12_24 0 1680))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_23 1211 2729 (by decide +kernel)) (Block.ok.part holds12_24 0 1680 (by decide +kernel)))

theorem holds11_19 : Block.ok 20 data11_19 :=
  Block.pass (b := (Block.add (Block.part data12_22 658 3283) (Block.part data12_23 0 1211))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_22 658 3283 (by decide +kernel)) (Block.ok.part holds12_23 0 1211 (by decide +kernel)))
