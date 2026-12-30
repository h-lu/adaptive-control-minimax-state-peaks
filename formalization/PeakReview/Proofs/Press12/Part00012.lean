module

public import PeakReview.Proofs.Press12.Part00006

/-! Terminal root 12. The kernel checks every transition on 146,671 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds43_1 : Block.ok 12 data43_1 :=
  Block.pass (b := (Block.add (Block.part data44_0 2317 1739) (Block.part data44_1 0 378))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_0 2317 1739 (by decide +kernel)) (Block.ok.part holds44_1 0 378 (by decide +kernel)))

theorem holds43_0 : Block.ok 12 data43_0 :=
  Block.pass (b := (Block.part data44_0 0 2317)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_0 0 2317 (by decide +kernel))

theorem holds42_30 : Block.ok 12 data42_30 :=
  Block.pass (b := (Block.part data43_18 2618 1382)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_18 2618 1382 (by decide +kernel))

theorem holds42_29 : Block.ok 12 data42_29 :=
  Block.pass (b := (Block.part data43_18 1203 1415)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_18 1203 1415 (by decide +kernel))

theorem holds42_28 : Block.ok 12 data42_28 :=
  Block.pass (b := (Block.add (Block.part data43_17 2997 1002) (Block.part data43_18 0 1203))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_17 2997 1002 (by decide +kernel)) (Block.ok.part holds43_18 0 1203 (by decide +kernel)))

theorem holds42_27 : Block.ok 12 data42_27 :=
  Block.pass (b := (Block.part data43_17 1042 1955)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_17 1042 1955 (by decide +kernel))

theorem holds42_26 : Block.ok 12 data42_26 :=
  Block.pass (b := (Block.add (Block.part data43_16 2648 1351) (Block.part data43_17 0 1042))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_16 2648 1351 (by decide +kernel)) (Block.ok.part holds43_17 0 1042 (by decide +kernel)))

theorem holds42_25 : Block.ok 12 data42_25 :=
  Block.pass (b := (Block.part data43_16 88 2560)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_16 88 2560 (by decide +kernel))

theorem holds42_24 : Block.ok 12 data42_24 :=
  Block.pass (b := (Block.add (Block.part data43_15 1496 2504) (Block.part data43_16 0 88))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_15 1496 2504 (by decide +kernel)) (Block.ok.part holds43_16 0 88 (by decide +kernel)))

theorem holds42_23 : Block.ok 12 data42_23 :=
  Block.pass (b := (Block.add (Block.part data43_14 2906 1093) (Block.part data43_15 0 1496))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_14 2906 1093 (by decide +kernel)) (Block.ok.part holds43_15 0 1496 (by decide +kernel)))

theorem holds42_22 : Block.ok 12 data42_22 :=
  Block.pass (b := (Block.part data43_14 459 2447)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_14 459 2447 (by decide +kernel))

theorem holds42_21 : Block.ok 12 data42_21 :=
  Block.pass (b := (Block.add (Block.part data43_13 1839 2160) (Block.part data43_14 0 459))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_13 1839 2160 (by decide +kernel)) (Block.ok.part holds43_14 0 459 (by decide +kernel)))

theorem holds42_20 : Block.ok 12 data42_20 :=
  Block.pass (b := (Block.add (Block.part data43_12 3820 180) (Block.part data43_13 0 1839))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_12 3820 180 (by decide +kernel)) (Block.ok.part holds43_13 0 1839 (by decide +kernel)))

theorem holds42_19 : Block.ok 12 data42_19 :=
  Block.pass (b := (Block.part data43_12 1720 2100)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_12 1720 2100 (by decide +kernel))

theorem holds42_18 : Block.ok 12 data42_18 :=
  Block.pass (b := (Block.add (Block.part data43_11 3520 479) (Block.part data43_12 0 1720))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_11 3520 479 (by decide +kernel)) (Block.ok.part holds43_12 0 1720 (by decide +kernel)))

theorem holds42_17 : Block.ok 12 data42_17 :=
  Block.pass (b := (Block.part data43_11 923 2597)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_11 923 2597 (by decide +kernel))

theorem holds42_16 : Block.ok 12 data42_16 :=
  Block.pass (b := (Block.add (Block.part data43_10 2542 1457) (Block.part data43_11 0 923))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_10 2542 1457 (by decide +kernel)) (Block.ok.part holds43_11 0 923 (by decide +kernel)))

theorem holds42_15 : Block.ok 12 data42_15 :=
  Block.pass (b := (Block.part data43_10 789 1753)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_10 789 1753 (by decide +kernel))

theorem holds42_14 : Block.ok 12 data42_14 :=
  Block.pass (b := (Block.add (Block.part data43_9 1916 2084) (Block.part data43_10 0 789))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_9 1916 2084 (by decide +kernel)) (Block.ok.part holds43_10 0 789 (by decide +kernel)))

theorem holds42_13 : Block.ok 12 data42_13 :=
  Block.pass (b := (Block.add (Block.part data43_8 2671 1328) (Block.part data43_9 0 1916))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_8 2671 1328 (by decide +kernel)) (Block.ok.part holds43_9 0 1916 (by decide +kernel)))

theorem holds42_12 : Block.ok 12 data42_12 :=
  Block.pass (b := (Block.add (Block.part data43_7 3206 793) (Block.part data43_8 0 2671))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_7 3206 793 (by decide +kernel)) (Block.ok.part holds43_8 0 2671 (by decide +kernel)))

theorem holds42_11 : Block.ok 12 data42_11 :=
  Block.pass (b := (Block.part data43_7 43 3163)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_7 43 3163 (by decide +kernel))

theorem holds42_10 : Block.ok 12 data42_10 :=
  Block.pass (b := (Block.add (Block.part data43_6 1773 2227) (Block.part data43_7 0 43))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_6 1773 2227 (by decide +kernel)) (Block.ok.part holds43_7 0 43 (by decide +kernel)))

theorem holds42_9 : Block.ok 12 data42_9 :=
  Block.pass (b := (Block.add (Block.part data43_5 3479 520) (Block.part data43_6 0 1773))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_5 3479 520 (by decide +kernel)) (Block.ok.part holds43_6 0 1773 (by decide +kernel)))

theorem holds42_8 : Block.ok 12 data42_8 :=
  Block.pass (b := (Block.part data43_5 1486 1993)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_5 1486 1993 (by decide +kernel))

theorem holds42_7 : Block.ok 12 data42_7 :=
  Block.pass (b := (Block.add (Block.part data43_4 2750 1249) (Block.part data43_5 0 1486))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_4 2750 1249 (by decide +kernel)) (Block.ok.part holds43_5 0 1486 (by decide +kernel)))

theorem holds42_6 : Block.ok 12 data42_6 :=
  Block.pass (b := (Block.part data43_4 143 2607)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_4 143 2607 (by decide +kernel))

theorem holds42_5 : Block.ok 12 data42_5 :=
  Block.pass (b := (Block.add (Block.part data43_3 1412 2588) (Block.part data43_4 0 143))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_3 1412 2588 (by decide +kernel)) (Block.ok.part holds43_4 0 143 (by decide +kernel)))

theorem holds42_4 : Block.ok 12 data42_4 :=
  Block.pass (b := (Block.add (Block.part data43_2 2457 1542) (Block.part data43_3 0 1412))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_2 2457 1542 (by decide +kernel)) (Block.ok.part holds43_3 0 1412 (by decide +kernel)))

theorem holds42_3 : Block.ok 12 data42_3 :=
  Block.pass (b := (Block.add (Block.part data43_1 3817 182) (Block.part data43_2 0 2457))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_1 3817 182 (by decide +kernel)) (Block.ok.part holds43_2 0 2457 (by decide +kernel)))

theorem holds42_2 : Block.ok 12 data42_2 :=
  Block.pass (b := (Block.part data43_1 1470 2347)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_1 1470 2347 (by decide +kernel))

theorem holds42_1 : Block.ok 12 data42_1 :=
  Block.pass (b := (Block.add (Block.part data43_0 2740 1259) (Block.part data43_1 0 1470))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_0 2740 1259 (by decide +kernel)) (Block.ok.part holds43_1 0 1470 (by decide +kernel)))

theorem holds42_0 : Block.ok 12 data42_0 :=
  Block.pass (b := (Block.part data43_0 0 2740)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_0 0 2740 (by decide +kernel))

theorem holds41_50 : Block.ok 12 data41_50 :=
  Block.pass (b := (Block.part data42_30 2435 1645)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_30 2435 1645 (by decide +kernel))

theorem holds41_49 : Block.ok 12 data41_49 :=
  Block.pass (b := (Block.part data42_30 238 2197)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_30 238 2197 (by decide +kernel))

theorem holds41_48 : Block.ok 12 data41_48 :=
  Block.pass (b := (Block.add (Block.part data42_29 2628 1451) (Block.part data42_30 0 238))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_29 2628 1451 (by decide +kernel)) (Block.ok.part holds42_30 0 238 (by decide +kernel)))
