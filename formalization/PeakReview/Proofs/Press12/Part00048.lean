module

public import PeakReview.Proofs.Press12.Part00042

/-! Terminal root 12. The kernel checks every transition on 147,083 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds39_55 : Block.ok 12 data39_55 :=
  Block.pass (b := (Block.part data40_40 501 2711)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_40 501 2711 (by decide +kernel))

theorem holds39_54 : Block.ok 12 data39_54 :=
  Block.pass (b := (Block.add (Block.part data40_39 2004 2048) (Block.part data40_40 0 501))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_39 2004 2048 (by decide +kernel)) (Block.ok.part holds40_40 0 501 (by decide +kernel)))

theorem holds39_53 : Block.ok 12 data39_53 :=
  Block.pass (b := (Block.add (Block.part data40_38 3680 373) (Block.part data40_39 0 2004))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_38 3680 373 (by decide +kernel)) (Block.ok.part holds40_39 0 2004 (by decide +kernel)))

theorem holds39_52 : Block.ok 12 data39_52 :=
  Block.pass (b := (Block.part data40_38 1303 2377)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_38 1303 2377 (by decide +kernel))

theorem holds39_51 : Block.ok 12 data39_51 :=
  Block.pass (b := (Block.add (Block.part data40_37 2761 1291) (Block.part data40_38 0 1303))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_37 2761 1291 (by decide +kernel)) (Block.ok.part holds40_38 0 1303 (by decide +kernel)))

theorem holds39_50 : Block.ok 12 data39_50 :=
  Block.pass (b := (Block.add (Block.part data40_36 3987 66) (Block.part data40_37 0 2761))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_36 3987 66 (by decide +kernel)) (Block.ok.part holds40_37 0 2761 (by decide +kernel)))

theorem holds39_49 : Block.ok 12 data39_49 :=
  Block.pass (b := (Block.part data40_36 1138 2849)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_36 1138 2849 (by decide +kernel))

theorem holds39_48 : Block.ok 12 data39_48 :=
  Block.pass (b := (Block.add (Block.part data40_35 2197 1855) (Block.part data40_36 0 1138))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_35 2197 1855 (by decide +kernel)) (Block.ok.part holds40_36 0 1138 (by decide +kernel)))

theorem holds39_47 : Block.ok 12 data39_47 :=
  Block.pass (b := (Block.add (Block.part data40_34 3304 749) (Block.part data40_35 0 2197))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_34 3304 749 (by decide +kernel)) (Block.ok.part holds40_35 0 2197 (by decide +kernel)))

theorem holds39_46 : Block.ok 12 data39_46 :=
  Block.pass (b := (Block.part data40_34 257 3047)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_34 257 3047 (by decide +kernel))

theorem holds39_45 : Block.ok 12 data39_45 :=
  Block.pass (b := (Block.add (Block.part data40_33 1456 2596) (Block.part data40_34 0 257))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_33 1456 2596 (by decide +kernel)) (Block.ok.part holds40_34 0 257 (by decide +kernel)))

theorem holds39_44 : Block.ok 12 data39_44 :=
  Block.pass (b := (Block.add (Block.part data40_32 2425 1628) (Block.part data40_33 0 1456))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_32 2425 1628 (by decide +kernel)) (Block.ok.part holds40_33 0 1456 (by decide +kernel)))

theorem holds39_43 : Block.ok 12 data39_43 :=
  Block.pass (b := (Block.add (Block.part data40_31 2986 1066) (Block.part data40_32 0 2425))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_31 2986 1066 (by decide +kernel)) (Block.ok.part holds40_32 0 2425 (by decide +kernel)))

theorem holds39_42 : Block.ok 12 data39_42 :=
  Block.pass (b := (Block.add (Block.part data40_30 3433 619) (Block.part data40_31 0 2986))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_30 3433 619 (by decide +kernel)) (Block.ok.part holds40_31 0 2986 (by decide +kernel)))

theorem holds39_41 : Block.ok 12 data39_41 :=
  Block.pass (b := (Block.add (Block.part data40_29 3964 89) (Block.part data40_30 0 3433))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_29 3964 89 (by decide +kernel)) (Block.ok.part holds40_30 0 3433 (by decide +kernel)))

theorem holds39_40 : Block.ok 12 data39_40 :=
  Block.pass (b := (Block.part data40_29 507 3457)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_29 507 3457 (by decide +kernel))

theorem holds39_39 : Block.ok 12 data39_39 :=
  Block.pass (b := (Block.add (Block.part data40_28 1320 2732) (Block.part data40_29 0 507))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_28 1320 2732 (by decide +kernel)) (Block.ok.part holds40_29 0 507 (by decide +kernel)))

theorem holds39_38 : Block.ok 12 data39_38 :=
  Block.pass (b := (Block.add (Block.part data40_27 2481 1572) (Block.part data40_28 0 1320))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_27 2481 1572 (by decide +kernel)) (Block.ok.part holds40_28 0 1320 (by decide +kernel)))

theorem holds39_37 : Block.ok 12 data39_37 :=
  Block.pass (b := (Block.add (Block.part data40_26 3860 192) (Block.part data40_27 0 2481))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_26 3860 192 (by decide +kernel)) (Block.ok.part holds40_27 0 2481 (by decide +kernel)))

theorem holds39_36 : Block.ok 12 data39_36 :=
  Block.pass (b := (Block.part data40_26 930 2930)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_26 930 2930 (by decide +kernel))

theorem holds39_35 : Block.ok 12 data39_35 :=
  Block.pass (b := (Block.add (Block.part data40_25 2137 1916) (Block.part data40_26 0 930))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_25 2137 1916 (by decide +kernel)) (Block.ok.part holds40_26 0 930 (by decide +kernel)))

theorem holds39_34 : Block.ok 12 data39_34 :=
  Block.pass (b := (Block.add (Block.part data40_24 2995 1057) (Block.part data40_25 0 2137))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_24 2995 1057 (by decide +kernel)) (Block.ok.part holds40_25 0 2137 (by decide +kernel)))

theorem holds39_33 : Block.ok 12 data39_33 :=
  Block.pass (b := (Block.part data40_24 137 2858)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_24 137 2858 (by decide +kernel))

theorem holds39_32 : Block.ok 12 data39_32 :=
  Block.pass (b := (Block.add (Block.part data40_23 1548 2505) (Block.part data40_24 0 137))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_23 1548 2505 (by decide +kernel)) (Block.ok.part holds40_24 0 137 (by decide +kernel)))

theorem holds39_31 : Block.ok 12 data39_31 :=
  Block.pass (b := (Block.add (Block.part data40_22 2878 1174) (Block.part data40_23 0 1548))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_22 2878 1174 (by decide +kernel)) (Block.ok.part holds40_23 0 1548 (by decide +kernel)))

theorem holds39_30 : Block.ok 12 data39_30 :=
  Block.pass (b := (Block.part data40_22 487 2391)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_22 487 2391 (by decide +kernel))

theorem holds39_29 : Block.ok 12 data39_29 :=
  Block.pass (b := (Block.add (Block.part data40_21 2242 1811) (Block.part data40_22 0 487))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_21 2242 1811 (by decide +kernel)) (Block.ok.part holds40_22 0 487 (by decide +kernel)))

theorem holds39_28 : Block.ok 12 data39_28 :=
  Block.pass (b := (Block.add (Block.part data40_20 3792 260) (Block.part data40_21 0 2242))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_20 3792 260 (by decide +kernel)) (Block.ok.part holds40_21 0 2242 (by decide +kernel)))

theorem holds39_27 : Block.ok 12 data39_27 :=
  Block.pass (b := (Block.part data40_20 1430 2362)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_20 1430 2362 (by decide +kernel))

theorem holds39_26 : Block.ok 12 data39_26 :=
  Block.pass (b := (Block.add (Block.part data40_19 2837 1216) (Block.part data40_20 0 1430))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_19 2837 1216 (by decide +kernel)) (Block.ok.part holds40_20 0 1430 (by decide +kernel)))

theorem holds39_25 : Block.ok 12 data39_25 :=
  Block.pass (b := (Block.part data40_19 14 2823)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_19 14 2823 (by decide +kernel))

theorem holds39_24 : Block.ok 12 data39_24 :=
  Block.pass (b := (Block.add (Block.part data40_18 1146 2906) (Block.part data40_19 0 14))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_18 1146 2906 (by decide +kernel)) (Block.ok.part holds40_19 0 14 (by decide +kernel)))

theorem holds39_23 : Block.ok 12 data39_23 :=
  Block.pass (b := (Block.add (Block.part data40_17 2413 1640) (Block.part data40_18 0 1146))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_17 2413 1640 (by decide +kernel)) (Block.ok.part holds40_18 0 1146 (by decide +kernel)))

theorem holds39_22 : Block.ok 12 data39_22 :=
  Block.pass (b := (Block.add (Block.part data40_16 3400 652) (Block.part data40_17 0 2413))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_16 3400 652 (by decide +kernel)) (Block.ok.part holds40_17 0 2413 (by decide +kernel)))

theorem holds39_21 : Block.ok 12 data39_21 :=
  Block.pass (b := (Block.part data40_16 17 3383)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_16 17 3383 (by decide +kernel))

theorem holds39_20 : Block.ok 12 data39_20 :=
  Block.pass (b := (Block.add (Block.part data40_15 525 3527) (Block.part data40_16 0 17))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_15 525 3527 (by decide +kernel)) (Block.ok.part holds40_16 0 17 (by decide +kernel)))
