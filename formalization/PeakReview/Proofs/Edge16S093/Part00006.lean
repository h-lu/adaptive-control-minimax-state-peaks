module

public import PeakReview.Proofs.Edge16S093S000.Part00004
public import PeakReview.Proofs.Edge16S093S001.Part00004
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S093.Data

/-! Terminal root 16. The kernel checks every transition on 167,122 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S093
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds27_32 : Block.ok 16 data27_32 :=
  Block.pass (b := (Block.part Edge16S093S001.data0_12 199 3564)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S093S001.holds0_12 199 3564 (by decide +kernel))

theorem holds27_31 : Block.ok 16 data27_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S001.data0_11 832 2930) (Block.part Edge16S093S001.data0_12 0 199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S001.holds0_11 832 2930 (by decide +kernel)) (Block.ok.part Edge16S093S001.holds0_12 0 199 (by decide +kernel)))

theorem holds27_30 : Block.ok 16 data27_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S001.data0_10 1637 2125) (Block.part Edge16S093S001.data0_11 0 832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S001.holds0_10 1637 2125 (by decide +kernel)) (Block.ok.part Edge16S093S001.holds0_11 0 832 (by decide +kernel)))

theorem holds27_29 : Block.ok 16 data27_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S001.data0_9 2356 1406) (Block.part Edge16S093S001.data0_10 0 1637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S001.holds0_9 2356 1406 (by decide +kernel)) (Block.ok.part Edge16S093S001.holds0_10 0 1637 (by decide +kernel)))

theorem holds27_28 : Block.ok 16 data27_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S001.data0_8 3123 639) (Block.part Edge16S093S001.data0_9 0 2356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S001.holds0_8 3123 639 (by decide +kernel)) (Block.ok.part Edge16S093S001.holds0_9 0 2356 (by decide +kernel)))

theorem holds27_27 : Block.ok 16 data27_27 :=
  Block.pass (b := (Block.part Edge16S093S001.data0_8 132 2991)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S093S001.holds0_8 132 2991 (by decide +kernel))

theorem holds27_26 : Block.ok 16 data27_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S001.data0_7 917 2845) (Block.part Edge16S093S001.data0_8 0 132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S001.holds0_7 917 2845 (by decide +kernel)) (Block.ok.part Edge16S093S001.holds0_8 0 132 (by decide +kernel)))

theorem holds27_25 : Block.ok 16 data27_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S001.data0_6 1804 1958) (Block.part Edge16S093S001.data0_7 0 917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S001.holds0_6 1804 1958 (by decide +kernel)) (Block.ok.part Edge16S093S001.holds0_7 0 917 (by decide +kernel)))

theorem holds27_24 : Block.ok 16 data27_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S001.data0_5 2568 1194) (Block.part Edge16S093S001.data0_6 0 1804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S001.holds0_5 2568 1194 (by decide +kernel)) (Block.ok.part Edge16S093S001.holds0_6 0 1804 (by decide +kernel)))

theorem holds27_23 : Block.ok 16 data27_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S001.data0_4 3175 587) (Block.part Edge16S093S001.data0_5 0 2568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S001.holds0_4 3175 587 (by decide +kernel)) (Block.ok.part Edge16S093S001.holds0_5 0 2568 (by decide +kernel)))

theorem holds27_22 : Block.ok 16 data27_22 :=
  Block.pass (b := (Block.part Edge16S093S001.data0_4 49 3126)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S093S001.holds0_4 49 3126 (by decide +kernel))

theorem holds27_21 : Block.ok 16 data27_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S001.data0_3 731 3031) (Block.part Edge16S093S001.data0_4 0 49))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S001.holds0_3 731 3031 (by decide +kernel)) (Block.ok.part Edge16S093S001.holds0_4 0 49 (by decide +kernel)))

theorem holds27_20 : Block.ok 16 data27_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S001.data0_2 1401 2361) (Block.part Edge16S093S001.data0_3 0 731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S001.holds0_2 1401 2361 (by decide +kernel)) (Block.ok.part Edge16S093S001.holds0_3 0 731 (by decide +kernel)))

theorem holds27_19 : Block.ok 16 data27_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S001.data0_1 2154 1608) (Block.part Edge16S093S001.data0_2 0 1401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S001.holds0_1 2154 1608 (by decide +kernel)) (Block.ok.part Edge16S093S001.holds0_2 0 1401 (by decide +kernel)))

theorem holds27_18 : Block.ok 16 data27_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S001.data0_0 2854 908) (Block.part Edge16S093S001.data0_1 0 2154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S001.holds0_0 2854 908 (by decide +kernel)) (Block.ok.part Edge16S093S001.holds0_1 0 2154 (by decide +kernel)))

theorem holds27_17 : Block.ok 16 data27_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S000.data0_12 3626 137) (Block.part Edge16S093S001.data0_0 0 2854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S000.holds0_12 3626 137 (by decide +kernel)) (Block.ok.part Edge16S093S001.holds0_0 0 2854 (by decide +kernel)))

theorem holds27_16 : Block.ok 16 data27_16 :=
  Block.pass (b := (Block.part Edge16S093S000.data0_12 650 2976)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S093S000.holds0_12 650 2976 (by decide +kernel))

theorem holds27_15 : Block.ok 16 data27_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S000.data0_11 1224 2538) (Block.part Edge16S093S000.data0_12 0 650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S000.holds0_11 1224 2538 (by decide +kernel)) (Block.ok.part Edge16S093S000.holds0_12 0 650 (by decide +kernel)))

theorem holds27_14 : Block.ok 16 data27_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S000.data0_10 1761 2001) (Block.part Edge16S093S000.data0_11 0 1224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S000.holds0_10 1761 2001 (by decide +kernel)) (Block.ok.part Edge16S093S000.holds0_11 0 1224 (by decide +kernel)))

theorem holds27_13 : Block.ok 16 data27_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S000.data0_9 2414 1348) (Block.part Edge16S093S000.data0_10 0 1761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S000.holds0_9 2414 1348 (by decide +kernel)) (Block.ok.part Edge16S093S000.holds0_10 0 1761 (by decide +kernel)))

theorem holds27_12 : Block.ok 16 data27_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S000.data0_8 3239 523) (Block.part Edge16S093S000.data0_9 0 2414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S000.holds0_8 3239 523 (by decide +kernel)) (Block.ok.part Edge16S093S000.holds0_9 0 2414 (by decide +kernel)))

theorem holds27_11 : Block.ok 16 data27_11 :=
  Block.pass (b := (Block.part Edge16S093S000.data0_8 301 2938)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S093S000.holds0_8 301 2938 (by decide +kernel))

theorem holds27_10 : Block.ok 16 data27_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S000.data0_7 1229 2533) (Block.part Edge16S093S000.data0_8 0 301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S000.holds0_7 1229 2533 (by decide +kernel)) (Block.ok.part Edge16S093S000.holds0_8 0 301 (by decide +kernel)))

theorem holds27_9 : Block.ok 16 data27_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S000.data0_6 2439 1323) (Block.part Edge16S093S000.data0_7 0 1229))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S000.holds0_6 2439 1323 (by decide +kernel)) (Block.ok.part Edge16S093S000.holds0_7 0 1229 (by decide +kernel)))

theorem holds27_8 : Block.ok 16 data27_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S000.data0_5 3614 148) (Block.part Edge16S093S000.data0_6 0 2439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S000.holds0_5 3614 148 (by decide +kernel)) (Block.ok.part Edge16S093S000.holds0_6 0 2439 (by decide +kernel)))

theorem holds27_7 : Block.ok 16 data27_7 :=
  Block.pass (b := (Block.part Edge16S093S000.data0_5 637 2977)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S093S000.holds0_5 637 2977 (by decide +kernel))

theorem holds27_6 : Block.ok 16 data27_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S000.data0_4 1528 2234) (Block.part Edge16S093S000.data0_5 0 637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S000.holds0_4 1528 2234 (by decide +kernel)) (Block.ok.part Edge16S093S000.holds0_5 0 637 (by decide +kernel)))

theorem holds27_5 : Block.ok 16 data27_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S000.data0_3 3005 757) (Block.part Edge16S093S000.data0_4 0 1528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S000.holds0_3 3005 757 (by decide +kernel)) (Block.ok.part Edge16S093S000.holds0_4 0 1528 (by decide +kernel)))

theorem holds27_4 : Block.ok 16 data27_4 :=
  Block.pass (b := (Block.part Edge16S093S000.data0_3 269 2736)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S093S000.holds0_3 269 2736 (by decide +kernel))

theorem holds27_3 : Block.ok 16 data27_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S000.data0_2 859 2903) (Block.part Edge16S093S000.data0_3 0 269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S000.holds0_2 859 2903 (by decide +kernel)) (Block.ok.part Edge16S093S000.holds0_3 0 269 (by decide +kernel)))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S000.data0_1 1279 2483) (Block.part Edge16S093S000.data0_2 0 859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S000.holds0_1 1279 2483 (by decide +kernel)) (Block.ok.part Edge16S093S000.holds0_2 0 859 (by decide +kernel)))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S093S000.data0_0 2215 1547) (Block.part Edge16S093S000.data0_1 0 1279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S093S000.holds0_0 2215 1547 (by decide +kernel)) (Block.ok.part Edge16S093S000.holds0_1 0 1279 (by decide +kernel)))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part Edge16S093S000.data0_0 0 2215)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S093S000.holds0_0 0 2215 (by decide +kernel))

theorem holds26_40 : Block.ok 16 data26_40 :=
  Block.pass (b := (Block.add (Block.part data27_31 3641 333) data27_32)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_31 3641 333 (by decide +kernel)) holds27_32)

theorem holds26_39 : Block.ok 16 data26_39 :=
  Block.pass (b := (Block.add (Block.part data27_30 3569 405) (Block.part data27_31 0 3641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_30 3569 405 (by decide +kernel)) (Block.ok.part holds27_31 0 3641 (by decide +kernel)))

theorem holds26_38 : Block.ok 16 data26_38 :=
  Block.pass (b := (Block.add (Block.part data27_29 3553 421) (Block.part data27_30 0 3569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_29 3553 421 (by decide +kernel)) (Block.ok.part holds27_30 0 3569 (by decide +kernel)))

theorem holds26_37 : Block.ok 16 data26_37 :=
  Block.pass (b := (Block.add (Block.part data27_28 3631 343) (Block.part data27_29 0 3553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_28 3631 343 (by decide +kernel)) (Block.ok.part holds27_29 0 3553 (by decide +kernel)))

theorem holds26_36 : Block.ok 16 data26_36 :=
  Block.pass (b := (Block.add (Block.part data27_27 3964 10) (Block.part data27_28 0 3631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_27 3964 10 (by decide +kernel)) (Block.ok.part holds27_28 0 3631 (by decide +kernel)))

theorem holds26_35 : Block.ok 16 data26_35 :=
  Block.pass (b := (Block.part data27_27 347 3617)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_27 347 3617 (by decide +kernel))

theorem holds26_34 : Block.ok 16 data26_34 :=
  Block.pass (b := (Block.add (Block.part data27_26 665 3309) (Block.part data27_27 0 347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_26 665 3309 (by decide +kernel)) (Block.ok.part holds27_27 0 347 (by decide +kernel)))

theorem holds26_33 : Block.ok 16 data26_33 :=
  Block.pass (b := (Block.add (Block.part data27_25 1084 2890) (Block.part data27_26 0 665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_25 1084 2890 (by decide +kernel)) (Block.ok.part holds27_26 0 665 (by decide +kernel)))

theorem holds26_32 : Block.ok 16 data26_32 :=
  Block.pass (b := (Block.add (Block.part data27_24 1615 2359) (Block.part data27_25 0 1084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_24 1615 2359 (by decide +kernel)) (Block.ok.part holds27_25 0 1084 (by decide +kernel)))
