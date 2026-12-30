module

public import PeakReview.Proofs.Press22.Part00074

/-! Terminal root 22. The kernel checks every transition on 145,489 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds30_53 : Block.ok 22 data30_53 :=
  Block.pass (b := (Block.add (Block.part data31_50 2819 1217) (Block.part data31_51 0 2427))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_50 2819 1217 (by decide +kernel)) (Block.ok.part holds31_51 0 2427 (by decide +kernel)))

theorem holds30_52 : Block.ok 22 data30_52 :=
  Block.pass (b := (Block.add (Block.part data31_49 3346 689) (Block.part data31_50 0 2819))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_49 3346 689 (by decide +kernel)) (Block.ok.part holds31_50 0 2819 (by decide +kernel)))

theorem holds30_51 : Block.ok 22 data30_51 :=
  Block.pass (b := (Block.add (Block.part data31_48 4031 4) (Block.part data31_49 0 3346))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_48 4031 4 (by decide +kernel)) (Block.ok.part holds31_49 0 3346 (by decide +kernel)))

theorem holds30_50 : Block.ok 22 data30_50 :=
  Block.pass (b := (Block.part data31_48 802 3229)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_48 802 3229 (by decide +kernel))

theorem holds30_49 : Block.ok 22 data30_49 :=
  Block.pass (b := (Block.add (Block.part data31_47 1646 2389) (Block.part data31_48 0 802))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_47 1646 2389 (by decide +kernel)) (Block.ok.part holds31_48 0 802 (by decide +kernel)))

theorem holds30_48 : Block.ok 22 data30_48 :=
  Block.pass (b := (Block.add (Block.part data31_46 2450 1585) (Block.part data31_47 0 1646))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_46 2450 1585 (by decide +kernel)) (Block.ok.part holds31_47 0 1646 (by decide +kernel)))

theorem holds30_47 : Block.ok 22 data30_47 :=
  Block.pass (b := (Block.add (Block.part data31_45 3199 836) (Block.part data31_46 0 2450))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_45 3199 836 (by decide +kernel)) (Block.ok.part holds31_46 0 2450 (by decide +kernel)))

theorem holds30_46 : Block.ok 22 data30_46 :=
  Block.pass (b := (Block.add (Block.part data31_44 4002 34) (Block.part data31_45 0 3199))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_44 4002 34 (by decide +kernel)) (Block.ok.part holds31_45 0 3199 (by decide +kernel)))

theorem holds30_45 : Block.ok 22 data30_45 :=
  Block.pass (b := (Block.part data31_44 727 3275)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_44 727 3275 (by decide +kernel))

theorem holds30_44 : Block.ok 22 data30_44 :=
  Block.pass (b := (Block.add (Block.part data31_43 1241 2794) (Block.part data31_44 0 727))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_43 1241 2794 (by decide +kernel)) (Block.ok.part holds31_44 0 727 (by decide +kernel)))

theorem holds30_43 : Block.ok 22 data30_43 :=
  Block.pass (b := (Block.add (Block.part data31_42 1823 2212) (Block.part data31_43 0 1241))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_42 1823 2212 (by decide +kernel)) (Block.ok.part holds31_43 0 1241 (by decide +kernel)))

theorem holds30_42 : Block.ok 22 data30_42 :=
  Block.pass (b := (Block.add (Block.part data31_41 2302 1733) (Block.part data31_42 0 1823))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_41 2302 1733 (by decide +kernel)) (Block.ok.part holds31_42 0 1823 (by decide +kernel)))

theorem holds30_41 : Block.ok 22 data30_41 :=
  Block.pass (b := (Block.add (Block.part data31_40 2581 1454) (Block.part data31_41 0 2302))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_40 2581 1454 (by decide +kernel)) (Block.ok.part holds31_41 0 2302 (by decide +kernel)))

theorem holds30_40 : Block.ok 22 data30_40 :=
  Block.pass (b := (Block.add (Block.part data31_39 2915 1120) (Block.part data31_40 0 2581))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_39 2915 1120 (by decide +kernel)) (Block.ok.part holds31_40 0 2581 (by decide +kernel)))

theorem holds30_39 : Block.ok 22 data30_39 :=
  Block.pass (b := (Block.add (Block.part data31_38 3313 722) (Block.part data31_39 0 2915))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_38 3313 722 (by decide +kernel)) (Block.ok.part holds31_39 0 2915 (by decide +kernel)))

theorem holds30_38 : Block.ok 22 data30_38 :=
  Block.pass (b := (Block.add (Block.part data31_37 3613 423) (Block.part data31_38 0 3313))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_37 3613 423 (by decide +kernel)) (Block.ok.part holds31_38 0 3313 (by decide +kernel)))

theorem holds30_37 : Block.ok 22 data30_37 :=
  Block.pass (b := (Block.add (Block.part data31_36 3966 69) (Block.part data31_37 0 3613))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_36 3966 69 (by decide +kernel)) (Block.ok.part holds31_37 0 3613 (by decide +kernel)))

theorem holds30_36 : Block.ok 22 data30_36 :=
  Block.pass (b := (Block.part data31_36 277 3689)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_36 277 3689 (by decide +kernel))

theorem holds30_35 : Block.ok 22 data30_35 :=
  Block.pass (b := (Block.add (Block.part data31_35 406 3629) (Block.part data31_36 0 277))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_35 406 3629 (by decide +kernel)) (Block.ok.part holds31_36 0 277 (by decide +kernel)))

theorem holds30_34 : Block.ok 22 data30_34 :=
  Block.pass (b := (Block.add (Block.part data31_34 474 3561) (Block.part data31_35 0 406))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_34 474 3561 (by decide +kernel)) (Block.ok.part holds31_35 0 406 (by decide +kernel)))

theorem holds30_33 : Block.ok 22 data30_33 :=
  Block.pass (b := (Block.add (Block.part data31_33 412 3623) (Block.part data31_34 0 474))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_33 412 3623 (by decide +kernel)) (Block.ok.part holds31_34 0 474 (by decide +kernel)))

theorem holds30_32 : Block.ok 22 data30_32 :=
  Block.pass (b := (Block.add (Block.part data31_32 382 3653) (Block.part data31_33 0 412))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_32 382 3653 (by decide +kernel)) (Block.ok.part holds31_33 0 412 (by decide +kernel)))

theorem holds30_31 : Block.ok 22 data30_31 :=
  Block.pass (b := (Block.add (Block.part data31_31 225 3811) (Block.part data31_32 0 382))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_31 225 3811 (by decide +kernel)) (Block.ok.part holds31_32 0 382 (by decide +kernel)))

theorem holds30_30 : Block.ok 22 data30_30 :=
  Block.pass (b := (Block.add (Block.part data31_30 64 3971) (Block.part data31_31 0 225))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_30 64 3971 (by decide +kernel)) (Block.ok.part holds31_31 0 225 (by decide +kernel)))

theorem holds30_29 : Block.ok 22 data30_29 :=
  Block.pass (b := (Block.add (Block.part data31_28 3970 65) (Block.add data31_29 (Block.part data31_30 0 64)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_28 3970 65 (by decide +kernel)) (Block.ok.add holds31_29 (Block.ok.part holds31_30 0 64 (by decide +kernel))))

theorem holds30_28 : Block.ok 22 data30_28 :=
  Block.pass (b := (Block.add (Block.part data31_27 3803 232) (Block.part data31_28 0 3970))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_27 3803 232 (by decide +kernel)) (Block.ok.part holds31_28 0 3970 (by decide +kernel)))

theorem holds30_27 : Block.ok 22 data30_27 :=
  Block.pass (b := (Block.add (Block.part data31_26 3594 441) (Block.part data31_27 0 3803))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_26 3594 441 (by decide +kernel)) (Block.ok.part holds31_27 0 3803 (by decide +kernel)))

theorem holds30_26 : Block.ok 22 data30_26 :=
  Block.pass (b := (Block.add (Block.part data31_25 3513 523) (Block.part data31_26 0 3594))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_25 3513 523 (by decide +kernel)) (Block.ok.part holds31_26 0 3594 (by decide +kernel)))

theorem holds30_25 : Block.ok 22 data30_25 :=
  Block.pass (b := (Block.add (Block.part data31_24 3336 699) (Block.part data31_25 0 3513))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_24 3336 699 (by decide +kernel)) (Block.ok.part holds31_25 0 3513 (by decide +kernel)))

theorem holds30_24 : Block.ok 22 data30_24 :=
  Block.pass (b := (Block.add (Block.part data31_23 3198 837) (Block.part data31_24 0 3336))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_23 3198 837 (by decide +kernel)) (Block.ok.part holds31_24 0 3336 (by decide +kernel)))

theorem holds30_23 : Block.ok 22 data30_23 :=
  Block.pass (b := (Block.add (Block.part data31_22 3142 893) (Block.part data31_23 0 3198))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_22 3142 893 (by decide +kernel)) (Block.ok.part holds31_23 0 3198 (by decide +kernel)))

theorem holds30_22 : Block.ok 22 data30_22 :=
  Block.pass (b := (Block.add (Block.part data31_21 3052 983) (Block.part data31_22 0 3142))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_21 3052 983 (by decide +kernel)) (Block.ok.part holds31_22 0 3142 (by decide +kernel)))

theorem holds30_21 : Block.ok 22 data30_21 :=
  Block.pass (b := (Block.add (Block.part data31_20 3146 889) (Block.part data31_21 0 3052))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_20 3146 889 (by decide +kernel)) (Block.ok.part holds31_21 0 3052 (by decide +kernel)))

theorem holds30_20 : Block.ok 22 data30_20 :=
  Block.pass (b := (Block.add (Block.part data31_19 3255 780) (Block.part data31_20 0 3146))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_19 3255 780 (by decide +kernel)) (Block.ok.part holds31_20 0 3146 (by decide +kernel)))

theorem holds30_19 : Block.ok 22 data30_19 :=
  Block.pass (b := (Block.add (Block.part data31_18 3208 828) (Block.part data31_19 0 3255))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_18 3208 828 (by decide +kernel)) (Block.ok.part holds31_19 0 3255 (by decide +kernel)))

theorem holds30_18 : Block.ok 22 data30_18 :=
  Block.pass (b := (Block.add (Block.part data31_17 3175 860) (Block.part data31_18 0 3208))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_17 3175 860 (by decide +kernel)) (Block.ok.part holds31_18 0 3208 (by decide +kernel)))
