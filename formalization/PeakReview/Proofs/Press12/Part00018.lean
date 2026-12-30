module

public import PeakReview.Proofs.Press12.Part00012

/-! Terminal root 12. The kernel checks every transition on 146,558 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds41_47 : Block.ok 12 data41_47 :=
  Block.pass (b := (Block.part data42_29 302 2326)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_29 302 2326 (by decide +kernel))

theorem holds41_46 : Block.ok 12 data41_46 :=
  Block.pass (b := (Block.add (Block.part data42_28 1747 2332) (Block.part data42_29 0 302))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_28 1747 2332 (by decide +kernel)) (Block.ok.part holds42_29 0 302 (by decide +kernel)))

theorem holds41_45 : Block.ok 12 data41_45 :=
  Block.pass (b := (Block.add (Block.part data42_27 3041 1039) (Block.part data42_28 0 1747))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_27 3041 1039 (by decide +kernel)) (Block.ok.part holds42_28 0 1747 (by decide +kernel)))

theorem holds41_44 : Block.ok 12 data41_44 :=
  Block.pass (b := (Block.part data42_27 780 2261)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_27 780 2261 (by decide +kernel))

theorem holds41_43 : Block.ok 12 data41_43 :=
  Block.pass (b := (Block.add (Block.part data42_26 2072 2007) (Block.part data42_27 0 780))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_26 2072 2007 (by decide +kernel)) (Block.ok.part holds42_27 0 780 (by decide +kernel)))

theorem holds41_42 : Block.ok 12 data41_42 :=
  Block.pass (b := (Block.add (Block.part data42_25 3654 425) (Block.part data42_26 0 2072))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_25 3654 425 (by decide +kernel)) (Block.ok.part holds42_26 0 2072 (by decide +kernel)))

theorem holds41_41 : Block.ok 12 data41_41 :=
  Block.pass (b := (Block.part data42_25 1457 2197)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_25 1457 2197 (by decide +kernel))

theorem holds41_40 : Block.ok 12 data41_40 :=
  Block.pass (b := (Block.add (Block.part data42_24 3409 671) (Block.part data42_25 0 1457))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_24 3409 671 (by decide +kernel)) (Block.ok.part holds42_25 0 1457 (by decide +kernel)))

theorem holds41_39 : Block.ok 12 data41_39 :=
  Block.pass (b := (Block.part data42_24 1195 2214)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_24 1195 2214 (by decide +kernel))

theorem holds41_38 : Block.ok 12 data41_38 :=
  Block.pass (b := (Block.add (Block.part data42_23 2738 1341) (Block.part data42_24 0 1195))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_23 2738 1341 (by decide +kernel)) (Block.ok.part holds42_24 0 1195 (by decide +kernel)))

theorem holds41_37 : Block.ok 12 data41_37 :=
  Block.pass (b := (Block.part data42_23 134 2604)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_23 134 2604 (by decide +kernel))

theorem holds41_36 : Block.ok 12 data41_36 :=
  Block.pass (b := (Block.add (Block.part data42_22 1482 2597) (Block.part data42_23 0 134))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_22 1482 2597 (by decide +kernel)) (Block.ok.part holds42_23 0 134 (by decide +kernel)))

theorem holds41_35 : Block.ok 12 data41_35 :=
  Block.pass (b := (Block.add (Block.part data42_21 2370 1710) (Block.part data42_22 0 1482))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_21 2370 1710 (by decide +kernel)) (Block.ok.part holds42_22 0 1482 (by decide +kernel)))

theorem holds41_34 : Block.ok 12 data41_34 :=
  Block.pass (b := (Block.add (Block.part data42_20 3717 362) (Block.part data42_21 0 2370))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_20 3717 362 (by decide +kernel)) (Block.ok.part holds42_21 0 2370 (by decide +kernel)))

theorem holds41_33 : Block.ok 12 data41_33 :=
  Block.pass (b := (Block.part data42_20 1187 2530)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_20 1187 2530 (by decide +kernel))

theorem holds41_32 : Block.ok 12 data41_32 :=
  Block.pass (b := (Block.add (Block.part data42_19 2673 1406) (Block.part data42_20 0 1187))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_19 2673 1406 (by decide +kernel)) (Block.ok.part holds42_20 0 1187 (by decide +kernel)))

theorem holds41_31 : Block.ok 12 data41_31 :=
  Block.pass (b := (Block.part data42_19 472 2201)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_19 472 2201 (by decide +kernel))

theorem holds41_30 : Block.ok 12 data41_30 :=
  Block.pass (b := (Block.add (Block.part data42_18 2361 1719) (Block.part data42_19 0 472))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_18 2361 1719 (by decide +kernel)) (Block.ok.part holds42_19 0 472 (by decide +kernel)))

theorem holds41_29 : Block.ok 12 data41_29 :=
  Block.pass (b := (Block.part data42_18 235 2126)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_18 235 2126 (by decide +kernel))

theorem holds41_28 : Block.ok 12 data41_28 :=
  Block.pass (b := (Block.add (Block.part data42_17 1992 2087) (Block.part data42_18 0 235))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_17 1992 2087 (by decide +kernel)) (Block.ok.part holds42_18 0 235 (by decide +kernel)))

theorem holds41_27 : Block.ok 12 data41_27 :=
  Block.pass (b := (Block.add (Block.part data42_16 3638 441) (Block.part data42_17 0 1992))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_16 3638 441 (by decide +kernel)) (Block.ok.part holds42_17 0 1992 (by decide +kernel)))

theorem holds41_26 : Block.ok 12 data41_26 :=
  Block.pass (b := (Block.part data42_16 1061 2577)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_16 1061 2577 (by decide +kernel))

theorem holds41_25 : Block.ok 12 data41_25 :=
  Block.pass (b := (Block.add (Block.part data42_15 2918 1162) (Block.part data42_16 0 1061))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_15 2918 1162 (by decide +kernel)) (Block.ok.part holds42_16 0 1061 (by decide +kernel)))

theorem holds41_24 : Block.ok 12 data41_24 :=
  Block.pass (b := (Block.part data42_15 1415 1503)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_15 1415 1503 (by decide +kernel))

theorem holds41_23 : Block.ok 12 data41_23 :=
  Block.pass (b := (Block.add (Block.part data42_14 3189 890) (Block.part data42_15 0 1415))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_14 3189 890 (by decide +kernel)) (Block.ok.part holds42_15 0 1415 (by decide +kernel)))

theorem holds41_22 : Block.ok 12 data41_22 :=
  Block.pass (b := (Block.part data42_14 238 2951)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_14 238 2951 (by decide +kernel))

theorem holds41_21 : Block.ok 12 data41_21 :=
  Block.pass (b := (Block.add (Block.part data42_13 1391 2688) (Block.part data42_14 0 238))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_13 1391 2688 (by decide +kernel)) (Block.ok.part holds42_14 0 238 (by decide +kernel)))

theorem holds41_20 : Block.ok 12 data41_20 :=
  Block.pass (b := (Block.add (Block.part data42_12 1912 2168) (Block.part data42_13 0 1391))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_12 1912 2168 (by decide +kernel)) (Block.ok.part holds42_13 0 1391 (by decide +kernel)))

theorem holds41_19 : Block.ok 12 data41_19 :=
  Block.pass (b := (Block.add (Block.part data42_11 2558 1521) (Block.part data42_12 0 1912))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_11 2558 1521 (by decide +kernel)) (Block.ok.part holds42_12 0 1912 (by decide +kernel)))

theorem holds41_18 : Block.ok 12 data41_18 :=
  Block.pass (b := (Block.add (Block.part data42_10 3703 376) (Block.part data42_11 0 2558))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_10 3703 376 (by decide +kernel)) (Block.ok.part holds42_11 0 2558 (by decide +kernel)))

theorem holds41_17 : Block.ok 12 data41_17 :=
  Block.pass (b := (Block.part data42_10 1282 2421)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_10 1282 2421 (by decide +kernel))

theorem holds41_16 : Block.ok 12 data41_16 :=
  Block.pass (b := (Block.add (Block.part data42_9 3351 729) (Block.part data42_10 0 1282))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_9 3351 729 (by decide +kernel)) (Block.ok.part holds42_10 0 1282 (by decide +kernel)))

theorem holds41_15 : Block.ok 12 data41_15 :=
  Block.pass (b := (Block.part data42_9 1234 2117)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_9 1234 2117 (by decide +kernel))

theorem holds41_14 : Block.ok 12 data41_14 :=
  Block.pass (b := (Block.add (Block.part data42_8 3209 870) (Block.part data42_9 0 1234))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_8 3209 870 (by decide +kernel)) (Block.ok.part holds42_9 0 1234 (by decide +kernel)))

theorem holds41_13 : Block.ok 12 data41_13 :=
  Block.pass (b := (Block.part data42_8 1370 1839)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_8 1370 1839 (by decide +kernel))

theorem holds41_12 : Block.ok 12 data41_12 :=
  Block.pass (b := (Block.add (Block.part data42_7 3122 957) (Block.part data42_8 0 1370))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_7 3122 957 (by decide +kernel)) (Block.ok.part holds42_8 0 1370 (by decide +kernel)))
