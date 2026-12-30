module

public import PeakReview.Proofs.Edge16S051.Part00062

/-! Terminal root 16. The kernel checks every transition on 167,508 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_9 2658 1345) (Block.part data19_10 0 3507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 2658 1345 (by decide +kernel)) (Block.ok.part holds19_10 0 3507 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_8 1976 2026) (Block.part data19_9 0 2658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 1976 2026 (by decide +kernel)) (Block.ok.part holds19_9 0 2658 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_7 1161 2842) (Block.part data19_8 0 1976))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 1161 2842 (by decide +kernel)) (Block.ok.part holds19_8 0 1976 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_6 404 3598) (Block.part data19_7 0 1161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 404 3598 (by decide +kernel)) (Block.ok.part holds19_7 0 1161 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 3581 421) (Block.add data19_5 (Block.part data19_6 0 404)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3581 421 (by decide +kernel)) (Block.ok.add holds19_5 (Block.ok.part holds19_6 0 404 (by decide +kernel))))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 2702 1301) (Block.part data19_4 0 3581))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2702 1301 (by decide +kernel)) (Block.ok.part holds19_4 0 3581 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 1807 2195) (Block.part data19_3 0 2702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1807 2195 (by decide +kernel)) (Block.ok.part holds19_3 0 2702 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 927 3076) (Block.part data19_2 0 1807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 927 3076 (by decide +kernel)) (Block.ok.part holds19_2 0 1807 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 927 (by decide +kernel)))

theorem holds17_39 : Block.ok 16 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_47 3479 547) data18_48)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_47 3479 547 (by decide +kernel)) holds18_48)

theorem holds17_38 : Block.ok 16 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_46 2699 1326) (Block.part data18_47 0 3479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_46 2699 1326 (by decide +kernel)) (Block.ok.part holds18_47 0 3479 (by decide +kernel)))

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_45 1909 2117) (Block.part data18_46 0 2699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 1909 2117 (by decide +kernel)) (Block.ok.part holds18_46 0 2699 (by decide +kernel)))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_44 1196 2830) (Block.part data18_45 0 1909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 1196 2830 (by decide +kernel)) (Block.ok.part holds18_45 0 1909 (by decide +kernel)))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_43 423 3602) (Block.part data18_44 0 1196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 423 3602 (by decide +kernel)) (Block.ok.part holds18_44 0 1196 (by decide +kernel)))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_41 3477 549) (Block.add data18_42 (Block.part data18_43 0 423)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 3477 549 (by decide +kernel)) (Block.ok.add holds18_42 (Block.ok.part holds18_43 0 423 (by decide +kernel))))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_40 2548 1477) (Block.part data18_41 0 3477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 2548 1477 (by decide +kernel)) (Block.ok.part holds18_41 0 3477 (by decide +kernel)))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_39 1509 2517) (Block.part data18_40 0 2548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 1509 2517 (by decide +kernel)) (Block.ok.part holds18_40 0 2548 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_38 458 3568) (Block.part data18_39 0 1509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 458 3568 (by decide +kernel)) (Block.ok.part holds18_39 0 1509 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_36 3378 648) (Block.add data18_37 (Block.part data18_38 0 458)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 3378 648 (by decide +kernel)) (Block.ok.add holds18_37 (Block.ok.part holds18_38 0 458 (by decide +kernel))))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_35 2363 1663) (Block.part data18_36 0 3378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 2363 1663 (by decide +kernel)) (Block.ok.part holds18_36 0 3378 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_34 1301 2724) (Block.part data18_35 0 2363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 1301 2724 (by decide +kernel)) (Block.ok.part holds18_35 0 2363 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_33 296 3730) (Block.part data18_34 0 1301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 296 3730 (by decide +kernel)) (Block.ok.part holds18_34 0 1301 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_31 3411 614) (Block.add data18_32 (Block.part data18_33 0 296)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 3411 614 (by decide +kernel)) (Block.ok.add holds18_32 (Block.ok.part holds18_33 0 296 (by decide +kernel))))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_30 2430 1596) (Block.part data18_31 0 3411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 2430 1596 (by decide +kernel)) (Block.ok.part holds18_31 0 3411 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_29 1420 2606) (Block.part data18_30 0 2430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 1420 2606 (by decide +kernel)) (Block.ok.part holds18_30 0 2430 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_28 448 3577) (Block.part data18_29 0 1420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 448 3577 (by decide +kernel)) (Block.ok.part holds18_29 0 1420 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_26 3510 516) (Block.add data18_27 (Block.part data18_28 0 448)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 3510 516 (by decide +kernel)) (Block.ok.add holds18_27 (Block.ok.part holds18_28 0 448 (by decide +kernel))))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_25 2566 1459) (Block.part data18_26 0 3510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 2566 1459 (by decide +kernel)) (Block.ok.part holds18_26 0 3510 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_24 1616 2410) (Block.part data18_25 0 2566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 1616 2410 (by decide +kernel)) (Block.ok.part holds18_25 0 2566 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_23 507 3518) (Block.part data18_24 0 1616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 507 3518 (by decide +kernel)) (Block.ok.part holds18_24 0 1616 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_21 3479 547) (Block.add data18_22 (Block.part data18_23 0 507)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 3479 547 (by decide +kernel)) (Block.ok.add holds18_22 (Block.ok.part holds18_23 0 507 (by decide +kernel))))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_20 2386 1639) (Block.part data18_21 0 3479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 2386 1639 (by decide +kernel)) (Block.ok.part holds18_21 0 3479 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_19 1350 2676) (Block.part data18_20 0 2386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 1350 2676 (by decide +kernel)) (Block.ok.part holds18_20 0 2386 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_18 304 3722) (Block.part data18_19 0 1350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 304 3722 (by decide +kernel)) (Block.ok.part holds18_19 0 1350 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_16 3309 717) (Block.add data18_17 (Block.part data18_18 0 304)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 3309 717 (by decide +kernel)) (Block.ok.add holds18_17 (Block.ok.part holds18_18 0 304 (by decide +kernel))))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_15 2383 1643) (Block.part data18_16 0 3309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 2383 1643 (by decide +kernel)) (Block.ok.part holds18_16 0 3309 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_14 1529 2496) (Block.part data18_15 0 2383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 1529 2496 (by decide +kernel)) (Block.ok.part holds18_15 0 2383 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 716 3310) (Block.part data18_14 0 1529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 716 3310 (by decide +kernel)) (Block.ok.part holds18_14 0 1529 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_11 3885 140) (Block.add data18_12 (Block.part data18_13 0 716)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 3885 140 (by decide +kernel)) (Block.ok.add holds18_12 (Block.ok.part holds18_13 0 716 (by decide +kernel))))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_10 2895 1131) (Block.part data18_11 0 3885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 2895 1131 (by decide +kernel)) (Block.ok.part holds18_11 0 3885 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 2163 1863) (Block.part data18_10 0 2895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 2163 1863 (by decide +kernel)) (Block.ok.part holds18_10 0 2895 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 1562 2463) (Block.part data18_9 0 2163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 1562 2463 (by decide +kernel)) (Block.ok.part holds18_9 0 2163 (by decide +kernel)))
