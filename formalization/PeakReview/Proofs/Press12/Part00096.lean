module

public import PeakReview.Proofs.Press12.Part00090

/-! Terminal root 12. The kernel checks every transition on 147,453 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds37_48 : Block.ok 12 data37_48 :=
  Block.pass (b := (Block.add (Block.part data38_46 581 3512) (Block.part data38_47 0 223))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_46 581 3512 (by decide +kernel)) (Block.ok.part holds38_47 0 223 (by decide +kernel)))

theorem holds37_47 : Block.ok 12 data37_47 :=
  Block.pass (b := (Block.add (Block.part data38_45 895 3198) (Block.part data38_46 0 581))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_45 895 3198 (by decide +kernel)) (Block.ok.part holds38_46 0 581 (by decide +kernel)))

theorem holds37_46 : Block.ok 12 data37_46 :=
  Block.pass (b := (Block.add (Block.part data38_44 1269 2824) (Block.part data38_45 0 895))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_44 1269 2824 (by decide +kernel)) (Block.ok.part holds38_45 0 895 (by decide +kernel)))

theorem holds37_45 : Block.ok 12 data37_45 :=
  Block.pass (b := (Block.add (Block.part data38_43 1617 2476) (Block.part data38_44 0 1269))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_43 1617 2476 (by decide +kernel)) (Block.ok.part holds38_44 0 1269 (by decide +kernel)))

theorem holds37_44 : Block.ok 12 data37_44 :=
  Block.pass (b := (Block.add (Block.part data38_42 1756 2336) (Block.part data38_43 0 1617))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_42 1756 2336 (by decide +kernel)) (Block.ok.part holds38_43 0 1617 (by decide +kernel)))

theorem holds37_43 : Block.ok 12 data37_43 :=
  Block.pass (b := (Block.add (Block.part data38_41 1955 2138) (Block.part data38_42 0 1756))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_41 1955 2138 (by decide +kernel)) (Block.ok.part holds38_42 0 1756 (by decide +kernel)))

theorem holds37_42 : Block.ok 12 data37_42 :=
  Block.pass (b := (Block.add (Block.part data38_40 2199 1894) (Block.part data38_41 0 1955))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_40 2199 1894 (by decide +kernel)) (Block.ok.part holds38_41 0 1955 (by decide +kernel)))

theorem holds37_41 : Block.ok 12 data37_41 :=
  Block.pass (b := (Block.add (Block.part data38_39 2378 1715) (Block.part data38_40 0 2199))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_39 2378 1715 (by decide +kernel)) (Block.ok.part holds38_40 0 2199 (by decide +kernel)))

theorem holds37_40 : Block.ok 12 data37_40 :=
  Block.pass (b := (Block.add (Block.part data38_38 2459 1634) (Block.part data38_39 0 2378))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_38 2459 1634 (by decide +kernel)) (Block.ok.part holds38_39 0 2378 (by decide +kernel)))

theorem holds37_39 : Block.ok 12 data37_39 :=
  Block.pass (b := (Block.add (Block.part data38_37 2735 1358) (Block.part data38_38 0 2459))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_37 2735 1358 (by decide +kernel)) (Block.ok.part holds38_38 0 2459 (by decide +kernel)))

theorem holds37_38 : Block.ok 12 data37_38 :=
  Block.pass (b := (Block.add (Block.part data38_36 3131 962) (Block.part data38_37 0 2735))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_36 3131 962 (by decide +kernel)) (Block.ok.part holds38_37 0 2735 (by decide +kernel)))

theorem holds37_37 : Block.ok 12 data37_37 :=
  Block.pass (b := (Block.add (Block.part data38_35 3492 601) (Block.part data38_36 0 3131))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_35 3492 601 (by decide +kernel)) (Block.ok.part holds38_36 0 3131 (by decide +kernel)))

theorem holds37_36 : Block.ok 12 data37_36 :=
  Block.pass (b := (Block.add (Block.part data38_34 3930 163) (Block.part data38_35 0 3492))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_34 3930 163 (by decide +kernel)) (Block.ok.part holds38_35 0 3492 (by decide +kernel)))

theorem holds37_35 : Block.ok 12 data37_35 :=
  Block.pass (b := (Block.part data38_34 239 3691)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_34 239 3691 (by decide +kernel))

theorem holds37_34 : Block.ok 12 data37_34 :=
  Block.pass (b := (Block.add (Block.part data38_33 627 3465) (Block.part data38_34 0 239))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_33 627 3465 (by decide +kernel)) (Block.ok.part holds38_34 0 239 (by decide +kernel)))

theorem holds37_33 : Block.ok 12 data37_33 :=
  Block.pass (b := (Block.add (Block.part data38_32 938 3155) (Block.part data38_33 0 627))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_32 938 3155 (by decide +kernel)) (Block.ok.part holds38_33 0 627 (by decide +kernel)))

theorem holds37_32 : Block.ok 12 data37_32 :=
  Block.pass (b := (Block.add (Block.part data38_31 1162 2931) (Block.part data38_32 0 938))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_31 1162 2931 (by decide +kernel)) (Block.ok.part holds38_32 0 938 (by decide +kernel)))

theorem holds37_31 : Block.ok 12 data37_31 :=
  Block.pass (b := (Block.add (Block.part data38_30 1482 2611) (Block.part data38_31 0 1162))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_30 1482 2611 (by decide +kernel)) (Block.ok.part holds38_31 0 1162 (by decide +kernel)))

theorem holds37_30 : Block.ok 12 data37_30 :=
  Block.pass (b := (Block.add (Block.part data38_29 1622 2471) (Block.part data38_30 0 1482))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_29 1622 2471 (by decide +kernel)) (Block.ok.part holds38_30 0 1482 (by decide +kernel)))

theorem holds37_29 : Block.ok 12 data37_29 :=
  Block.pass (b := (Block.add (Block.part data38_28 1669 2424) (Block.part data38_29 0 1622))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_28 1669 2424 (by decide +kernel)) (Block.ok.part holds38_29 0 1622 (by decide +kernel)))

theorem holds37_28 : Block.ok 12 data37_28 :=
  Block.pass (b := (Block.add (Block.part data38_27 1492 2601) (Block.part data38_28 0 1669))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_27 1492 2601 (by decide +kernel)) (Block.ok.part holds38_28 0 1669 (by decide +kernel)))

theorem holds37_27 : Block.ok 12 data37_27 :=
  Block.pass (b := (Block.add (Block.part data38_26 1430 2663) (Block.part data38_27 0 1492))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_26 1430 2663 (by decide +kernel)) (Block.ok.part holds38_27 0 1492 (by decide +kernel)))

theorem holds37_26 : Block.ok 12 data37_26 :=
  Block.pass (b := (Block.add (Block.part data38_25 1640 2452) (Block.part data38_26 0 1430))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_25 1640 2452 (by decide +kernel)) (Block.ok.part holds38_26 0 1430 (by decide +kernel)))

theorem holds37_25 : Block.ok 12 data37_25 :=
  Block.pass (b := (Block.add (Block.part data38_24 1983 2110) (Block.part data38_25 0 1640))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_24 1983 2110 (by decide +kernel)) (Block.ok.part holds38_25 0 1640 (by decide +kernel)))

theorem holds37_24 : Block.ok 12 data37_24 :=
  Block.pass (b := (Block.add (Block.part data38_23 2312 1781) (Block.part data38_24 0 1983))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_23 2312 1781 (by decide +kernel)) (Block.ok.part holds38_24 0 1983 (by decide +kernel)))

theorem holds37_23 : Block.ok 12 data37_23 :=
  Block.pass (b := (Block.add (Block.part data38_22 2618 1475) (Block.part data38_23 0 2312))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_22 2618 1475 (by decide +kernel)) (Block.ok.part holds38_23 0 2312 (by decide +kernel)))

theorem holds37_22 : Block.ok 12 data37_22 :=
  Block.pass (b := (Block.add (Block.part data38_21 2827 1266) (Block.part data38_22 0 2618))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_21 2827 1266 (by decide +kernel)) (Block.ok.part holds38_22 0 2618 (by decide +kernel)))

theorem holds37_21 : Block.ok 12 data37_21 :=
  Block.pass (b := (Block.add (Block.part data38_20 2992 1101) (Block.part data38_21 0 2827))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_20 2992 1101 (by decide +kernel)) (Block.ok.part holds38_21 0 2827 (by decide +kernel)))

theorem holds37_20 : Block.ok 12 data37_20 :=
  Block.pass (b := (Block.add (Block.part data38_19 3179 914) (Block.part data38_20 0 2992))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_19 3179 914 (by decide +kernel)) (Block.ok.part holds38_20 0 2992 (by decide +kernel)))

theorem holds37_19 : Block.ok 12 data37_19 :=
  Block.pass (b := (Block.add (Block.part data38_18 3473 620) (Block.part data38_19 0 3179))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_18 3473 620 (by decide +kernel)) (Block.ok.part holds38_19 0 3179 (by decide +kernel)))

theorem holds37_18 : Block.ok 12 data37_18 :=
  Block.pass (b := (Block.add (Block.part data38_17 3633 460) (Block.part data38_18 0 3473))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_17 3633 460 (by decide +kernel)) (Block.ok.part holds38_18 0 3473 (by decide +kernel)))

theorem holds37_17 : Block.ok 12 data37_17 :=
  Block.pass (b := (Block.add (Block.part data38_16 3892 200) (Block.part data38_17 0 3633))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_16 3892 200 (by decide +kernel)) (Block.ok.part holds38_17 0 3633 (by decide +kernel)))

theorem holds37_16 : Block.ok 12 data37_16 :=
  Block.pass (b := (Block.add (Block.part data38_15 4055 38) (Block.part data38_16 0 3892))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_15 4055 38 (by decide +kernel)) (Block.ok.part holds38_16 0 3892 (by decide +kernel)))

theorem holds37_15 : Block.ok 12 data37_15 :=
  Block.pass (b := (Block.part data38_15 76 3979)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_15 76 3979 (by decide +kernel))

theorem holds37_14 : Block.ok 12 data37_14 :=
  Block.pass (b := (Block.add (Block.part data38_14 177 3916) (Block.part data38_15 0 76))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_14 177 3916 (by decide +kernel)) (Block.ok.part holds38_15 0 76 (by decide +kernel)))

theorem holds37_13 : Block.ok 12 data37_13 :=
  Block.pass (b := (Block.add (Block.part data38_13 381 3712) (Block.part data38_14 0 177))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_13 381 3712 (by decide +kernel)) (Block.ok.part holds38_14 0 177 (by decide +kernel)))
