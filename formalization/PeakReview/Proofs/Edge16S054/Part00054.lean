module

public import PeakReview.Proofs.Edge16S054.Part00048

/-! Terminal root 16. The kernel checks every transition on 145,074 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S054
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_35 3829 149) (Block.add data20_36 (Block.part data20_37 0 216)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 3829 149 (by decide +kernel)) (Block.ok.add holds20_36 (Block.ok.part holds20_37 0 216 (by decide +kernel))))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_34 3429 550) (Block.part data20_35 0 3829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 3429 550 (by decide +kernel)) (Block.ok.part holds20_35 0 3829 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_33 3061 918) (Block.part data20_34 0 3429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 3061 918 (by decide +kernel)) (Block.ok.part holds20_34 0 3429 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_32 2605 1373) (Block.part data20_33 0 3061))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 2605 1373 (by decide +kernel)) (Block.ok.part holds20_33 0 3061 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_31 2348 1631) (Block.part data20_32 0 2605))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 2348 1631 (by decide +kernel)) (Block.ok.part holds20_32 0 2605 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_30 1998 1981) (Block.part data20_31 0 2348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 1998 1981 (by decide +kernel)) (Block.ok.part holds20_31 0 2348 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_29 1484 2495) (Block.part data20_30 0 1998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 1484 2495 (by decide +kernel)) (Block.ok.part holds20_30 0 1998 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_28 1082 2896) (Block.part data20_29 0 1484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 1082 2896 (by decide +kernel)) (Block.ok.part holds20_29 0 1484 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_27 739 3240) (Block.part data20_28 0 1082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 739 3240 (by decide +kernel)) (Block.ok.part holds20_28 0 1082 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_26 567 3412) (Block.part data20_27 0 739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 567 3412 (by decide +kernel)) (Block.ok.part holds20_27 0 739 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_25 173 3805) (Block.part data20_26 0 567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 173 3805 (by decide +kernel)) (Block.ok.part holds20_26 0 567 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_23 3810 169) (Block.add data20_24 (Block.part data20_25 0 173)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 3810 169 (by decide +kernel)) (Block.ok.add holds20_24 (Block.ok.part holds20_25 0 173 (by decide +kernel))))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_22 3524 455) (Block.part data20_23 0 3810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 3524 455 (by decide +kernel)) (Block.ok.part holds20_23 0 3810 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_21 3134 844) (Block.part data20_22 0 3524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 3134 844 (by decide +kernel)) (Block.ok.part holds20_22 0 3524 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_20 2872 1107) (Block.part data20_21 0 3134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 2872 1107 (by decide +kernel)) (Block.ok.part holds20_21 0 3134 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_19 2472 1507) (Block.part data20_20 0 2872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 2472 1507 (by decide +kernel)) (Block.ok.part holds20_20 0 2872 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_18 2070 1909) (Block.part data20_19 0 2472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 2070 1909 (by decide +kernel)) (Block.ok.part holds20_19 0 2472 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_17 1869 2109) (Block.part data20_18 0 2070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 1869 2109 (by decide +kernel)) (Block.ok.part holds20_18 0 2070 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_16 1766 2213) (Block.part data20_17 0 1869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 1766 2213 (by decide +kernel)) (Block.ok.part holds20_17 0 1869 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_15 1634 2345) (Block.part data20_16 0 1766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 1634 2345 (by decide +kernel)) (Block.ok.part holds20_16 0 1766 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_14 1472 2506) (Block.part data20_15 0 1634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 1472 2506 (by decide +kernel)) (Block.ok.part holds20_15 0 1634 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_13 1421 2558) (Block.part data20_14 0 1472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 1421 2558 (by decide +kernel)) (Block.ok.part holds20_14 0 1472 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_12 1476 2503) (Block.part data20_13 0 1421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 1476 2503 (by decide +kernel)) (Block.ok.part holds20_13 0 1421 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_11 1480 2499) (Block.part data20_12 0 1476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1480 2499 (by decide +kernel)) (Block.ok.part holds20_12 0 1476 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_10 1764 2214) (Block.part data20_11 0 1480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 1764 2214 (by decide +kernel)) (Block.ok.part holds20_11 0 1480 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_9 2297 1682) (Block.part data20_10 0 1764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 2297 1682 (by decide +kernel)) (Block.ok.part holds20_10 0 1764 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_8 2772 1207) (Block.part data20_9 0 2297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2772 1207 (by decide +kernel)) (Block.ok.part holds20_9 0 2297 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_7 3287 691) (Block.part data20_8 0 2772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 3287 691 (by decide +kernel)) (Block.ok.part holds20_8 0 2772 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_6 3835 144) (Block.part data20_7 0 3287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 3835 144 (by decide +kernel)) (Block.ok.part holds20_7 0 3287 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.part data20_6 425 3410)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_6 425 3410 (by decide +kernel))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 1015 2964) (Block.part data20_6 0 425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1015 2964 (by decide +kernel)) (Block.ok.part holds20_6 0 425 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 1426 2553) (Block.part data20_5 0 1015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1426 2553 (by decide +kernel)) (Block.ok.part holds20_5 0 1015 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 1955 2023) (Block.part data20_4 0 1426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1955 2023 (by decide +kernel)) (Block.ok.part holds20_4 0 1426 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 2486 1493) (Block.part data20_3 0 1955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2486 1493 (by decide +kernel)) (Block.ok.part holds20_3 0 1955 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 2971 1008) (Block.part data20_2 0 2486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 2971 1008 (by decide +kernel)) (Block.ok.part holds20_2 0 2486 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3440 538) (Block.part data20_1 0 2971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3440 538 (by decide +kernel)) (Block.ok.part holds20_1 0 2971 (by decide +kernel)))
