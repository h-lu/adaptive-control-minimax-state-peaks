module

public import PeakReview.Proofs.Press8.Part00018

/-! Terminal root 8. The kernel checks every transition on 169,153 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds43_44 : Block.ok 8 data43_44 :=
  Block.pass (b := (Block.add (Block.part data44_32 1851 2233) (Block.part data44_33 0 968))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_32 1851 2233 (by decide +kernel)) (Block.ok.part holds44_33 0 968 (by decide +kernel)))

theorem holds43_43 : Block.ok 8 data43_43 :=
  Block.pass (b := (Block.add (Block.part data44_31 2610 1475) (Block.part data44_32 0 1851))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_31 2610 1475 (by decide +kernel)) (Block.ok.part holds44_32 0 1851 (by decide +kernel)))

theorem holds43_42 : Block.ok 8 data43_42 :=
  Block.pass (b := (Block.add (Block.part data44_30 3018 1066) (Block.part data44_31 0 2610))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_30 3018 1066 (by decide +kernel)) (Block.ok.part holds44_31 0 2610 (by decide +kernel)))

theorem holds43_41 : Block.ok 8 data43_41 :=
  Block.pass (b := (Block.add (Block.part data44_29 3562 523) (Block.part data44_30 0 3018))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_29 3562 523 (by decide +kernel)) (Block.ok.part holds44_30 0 3018 (by decide +kernel)))

theorem holds43_40 : Block.ok 8 data43_40 :=
  Block.pass (b := (Block.part data44_29 324 3238)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_29 324 3238 (by decide +kernel))

theorem holds43_39 : Block.ok 8 data43_39 :=
  Block.pass (b := (Block.add (Block.part data44_28 1069 3015) (Block.part data44_29 0 324))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_28 1069 3015 (by decide +kernel)) (Block.ok.part holds44_29 0 324 (by decide +kernel)))

theorem holds43_38 : Block.ok 8 data43_38 :=
  Block.pass (b := (Block.add (Block.part data44_27 1777 2307) (Block.part data44_28 0 1069))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_27 1777 2307 (by decide +kernel)) (Block.ok.part holds44_28 0 1069 (by decide +kernel)))

theorem holds43_37 : Block.ok 8 data43_37 :=
  Block.pass (b := (Block.add (Block.part data44_26 2371 1714) (Block.part data44_27 0 1777))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_26 2371 1714 (by decide +kernel)) (Block.ok.part holds44_27 0 1777 (by decide +kernel)))

theorem holds43_36 : Block.ok 8 data43_36 :=
  Block.pass (b := (Block.add (Block.part data44_25 2911 1173) (Block.part data44_26 0 2371))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_25 2911 1173 (by decide +kernel)) (Block.ok.part holds44_26 0 2371 (by decide +kernel)))

theorem holds43_35 : Block.ok 8 data43_35 :=
  Block.pass (b := (Block.add (Block.part data44_24 3699 385) (Block.part data44_25 0 2911))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_24 3699 385 (by decide +kernel)) (Block.ok.part holds44_25 0 2911 (by decide +kernel)))

theorem holds43_34 : Block.ok 8 data43_34 :=
  Block.pass (b := (Block.part data44_24 473 3226)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_24 473 3226 (by decide +kernel))

theorem holds43_33 : Block.ok 8 data43_33 :=
  Block.pass (b := (Block.add (Block.part data44_23 1380 2705) (Block.part data44_24 0 473))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_23 1380 2705 (by decide +kernel)) (Block.ok.part holds44_24 0 473 (by decide +kernel)))

theorem holds43_32 : Block.ok 8 data43_32 :=
  Block.pass (b := (Block.add (Block.part data44_22 2739 1345) (Block.part data44_23 0 1380))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_22 2739 1345 (by decide +kernel)) (Block.ok.part holds44_23 0 1380 (by decide +kernel)))

theorem holds43_31 : Block.ok 8 data43_31 :=
  Block.pass (b := (Block.part data44_22 111 2628)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_22 111 2628 (by decide +kernel))

theorem holds43_30 : Block.ok 8 data43_30 :=
  Block.pass (b := (Block.add (Block.part data44_21 1343 2742) (Block.part data44_22 0 111))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_21 1343 2742 (by decide +kernel)) (Block.ok.part holds44_22 0 111 (by decide +kernel)))

theorem holds43_29 : Block.ok 8 data43_29 :=
  Block.pass (b := (Block.add (Block.part data44_20 2311 1773) (Block.part data44_21 0 1343))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_20 2311 1773 (by decide +kernel)) (Block.ok.part holds44_21 0 1343 (by decide +kernel)))

theorem holds43_28 : Block.ok 8 data43_28 :=
  Block.pass (b := (Block.add (Block.part data44_19 3288 796) (Block.part data44_20 0 2311))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_19 3288 796 (by decide +kernel)) (Block.ok.part holds44_20 0 2311 (by decide +kernel)))

theorem holds43_27 : Block.ok 8 data43_27 :=
  Block.pass (b := (Block.part data44_19 250 3038)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_19 250 3038 (by decide +kernel))

theorem holds43_26 : Block.ok 8 data43_26 :=
  Block.pass (b := (Block.add (Block.part data44_18 1510 2575) (Block.part data44_19 0 250))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_18 1510 2575 (by decide +kernel)) (Block.ok.part holds44_19 0 250 (by decide +kernel)))

theorem holds43_25 : Block.ok 8 data43_25 :=
  Block.pass (b := (Block.add (Block.part data44_17 2773 1311) (Block.part data44_18 0 1510))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_17 2773 1311 (by decide +kernel)) (Block.ok.part holds44_18 0 1510 (by decide +kernel)))

theorem holds43_24 : Block.ok 8 data43_24 :=
  Block.pass (b := (Block.add (Block.part data44_16 3950 134) (Block.part data44_17 0 2773))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_16 3950 134 (by decide +kernel)) (Block.ok.part holds44_17 0 2773 (by decide +kernel)))

theorem holds43_23 : Block.ok 8 data43_23 :=
  Block.pass (b := (Block.part data44_16 956 2994)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_16 956 2994 (by decide +kernel))

theorem holds43_22 : Block.ok 8 data43_22 :=
  Block.pass (b := (Block.add (Block.part data44_15 1837 2248) (Block.part data44_16 0 956))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_15 1837 2248 (by decide +kernel)) (Block.ok.part holds44_16 0 956 (by decide +kernel)))

theorem holds43_21 : Block.ok 8 data43_21 :=
  Block.pass (b := (Block.add (Block.part data44_14 2750 1334) (Block.part data44_15 0 1837))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_14 2750 1334 (by decide +kernel)) (Block.ok.part holds44_15 0 1837 (by decide +kernel)))

theorem holds43_20 : Block.ok 8 data43_20 :=
  Block.pass (b := (Block.add (Block.part data44_13 3534 551) (Block.part data44_14 0 2750))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_13 3534 551 (by decide +kernel)) (Block.ok.part holds44_14 0 2750 (by decide +kernel)))

theorem holds43_19 : Block.ok 8 data43_19 :=
  Block.pass (b := (Block.part data44_13 161 3373)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_13 161 3373 (by decide +kernel))

theorem holds43_18 : Block.ok 8 data43_18 :=
  Block.pass (b := (Block.add (Block.part data44_12 909 3175) (Block.part data44_13 0 161))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_12 909 3175 (by decide +kernel)) (Block.ok.part holds44_13 0 161 (by decide +kernel)))

theorem holds43_17 : Block.ok 8 data43_17 :=
  Block.pass (b := (Block.add (Block.part data44_11 1837 2247) (Block.part data44_12 0 909))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_11 1837 2247 (by decide +kernel)) (Block.ok.part holds44_12 0 909 (by decide +kernel)))

theorem holds43_16 : Block.ok 8 data43_16 :=
  Block.pass (b := (Block.add (Block.part data44_10 2843 1242) (Block.part data44_11 0 1837))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_10 2843 1242 (by decide +kernel)) (Block.ok.part holds44_11 0 1837 (by decide +kernel)))

theorem holds43_15 : Block.ok 8 data43_15 :=
  Block.pass (b := (Block.add (Block.part data44_9 4056 28) (Block.part data44_10 0 2843))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_9 4056 28 (by decide +kernel)) (Block.ok.part holds44_10 0 2843 (by decide +kernel)))

theorem holds43_14 : Block.ok 8 data43_14 :=
  Block.pass (b := (Block.part data44_9 1256 2800)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_9 1256 2800 (by decide +kernel))

theorem holds43_13 : Block.ok 8 data43_13 :=
  Block.pass (b := (Block.add (Block.part data44_8 1884 2200) (Block.part data44_9 0 1256))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_8 1884 2200 (by decide +kernel)) (Block.ok.part holds44_9 0 1256 (by decide +kernel)))

theorem holds43_12 : Block.ok 8 data43_12 :=
  Block.pass (b := (Block.add (Block.part data44_7 2786 1299) (Block.part data44_8 0 1884))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_7 2786 1299 (by decide +kernel)) (Block.ok.part holds44_8 0 1884 (by decide +kernel)))

theorem holds43_11 : Block.ok 8 data43_11 :=
  Block.pass (b := (Block.add (Block.part data44_6 3974 110) (Block.part data44_7 0 2786))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_6 3974 110 (by decide +kernel)) (Block.ok.part holds44_7 0 2786 (by decide +kernel)))

theorem holds43_10 : Block.ok 8 data43_10 :=
  Block.pass (b := (Block.part data44_6 1289 2685)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_6 1289 2685 (by decide +kernel))

theorem holds43_9 : Block.ok 8 data43_9 :=
  Block.pass (b := (Block.add (Block.part data44_5 2476 1609) (Block.part data44_6 0 1289))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_5 2476 1609 (by decide +kernel)) (Block.ok.part holds44_6 0 1289 (by decide +kernel)))

theorem holds43_8 : Block.ok 8 data43_8 :=
  Block.pass (b := (Block.add (Block.part data44_4 3715 369) (Block.part data44_5 0 2476))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_4 3715 369 (by decide +kernel)) (Block.ok.part holds44_5 0 2476 (by decide +kernel)))

theorem holds43_7 : Block.ok 8 data43_7 :=
  Block.pass (b := (Block.part data44_4 1104 2611)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_4 1104 2611 (by decide +kernel))

theorem holds43_6 : Block.ok 8 data43_6 :=
  Block.pass (b := (Block.add (Block.part data44_3 2908 1176) (Block.part data44_4 0 1104))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_3 2908 1176 (by decide +kernel)) (Block.ok.part holds44_4 0 1104 (by decide +kernel)))

theorem holds43_5 : Block.ok 8 data43_5 :=
  Block.pass (b := (Block.part data44_3 185 2723)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_3 185 2723 (by decide +kernel))

theorem holds43_4 : Block.ok 8 data43_4 :=
  Block.pass (b := (Block.add (Block.part data44_2 1344 2741) (Block.part data44_3 0 185))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_2 1344 2741 (by decide +kernel)) (Block.ok.part holds44_3 0 185 (by decide +kernel)))

theorem holds43_3 : Block.ok 8 data43_3 :=
  Block.pass (b := (Block.add (Block.part data44_1 2789 1295) (Block.part data44_2 0 1344))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_1 2789 1295 (by decide +kernel)) (Block.ok.part holds44_2 0 1344 (by decide +kernel)))
