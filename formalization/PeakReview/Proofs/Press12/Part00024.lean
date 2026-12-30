module

public import PeakReview.Proofs.Press12.Part00018

/-! Terminal root 12. The kernel checks every transition on 146,112 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds41_11 : Block.ok 12 data41_11 :=
  Block.pass (b := (Block.part data42_7 649 2473)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_7 649 2473 (by decide +kernel))

theorem holds41_10 : Block.ok 12 data41_10 :=
  Block.pass (b := (Block.add (Block.part data42_6 1797 2283) (Block.part data42_7 0 649))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_6 1797 2283 (by decide +kernel)) (Block.ok.part holds42_7 0 649 (by decide +kernel)))

theorem holds41_9 : Block.ok 12 data41_9 :=
  Block.pass (b := (Block.add (Block.part data42_5 3164 915) (Block.part data42_6 0 1797))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_5 3164 915 (by decide +kernel)) (Block.ok.part holds42_6 0 1797 (by decide +kernel)))

theorem holds41_8 : Block.ok 12 data41_8 :=
  Block.pass (b := (Block.part data42_5 274 2890)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_5 274 2890 (by decide +kernel))

theorem holds41_7 : Block.ok 12 data41_7 :=
  Block.pass (b := (Block.add (Block.part data42_4 1211 2868) (Block.part data42_5 0 274))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_4 1211 2868 (by decide +kernel)) (Block.ok.part holds42_5 0 274 (by decide +kernel)))

theorem holds41_6 : Block.ok 12 data41_6 :=
  Block.pass (b := (Block.add (Block.part data42_3 2372 1708) (Block.part data42_4 0 1211))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_3 2372 1708 (by decide +kernel)) (Block.ok.part holds42_4 0 1211 (by decide +kernel)))

theorem holds41_5 : Block.ok 12 data41_5 :=
  Block.pass (b := (Block.add (Block.part data42_2 3872 207) (Block.part data42_3 0 2372))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_2 3872 207 (by decide +kernel)) (Block.ok.part holds42_3 0 2372 (by decide +kernel)))

theorem holds41_4 : Block.ok 12 data41_4 :=
  Block.pass (b := (Block.part data42_2 1212 2660)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_2 1212 2660 (by decide +kernel))

theorem holds41_3 : Block.ok 12 data41_3 :=
  Block.pass (b := (Block.add (Block.part data42_1 2705 1374) (Block.part data42_2 0 1212))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_1 2705 1374 (by decide +kernel)) (Block.ok.part holds42_2 0 1212 (by decide +kernel)))

theorem holds41_2 : Block.ok 12 data41_2 :=
  Block.pass (b := (Block.part data42_1 422 2283)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_1 422 2283 (by decide +kernel))

theorem holds41_1 : Block.ok 12 data41_1 :=
  Block.pass (b := (Block.add (Block.part data42_0 2315 1764) (Block.part data42_1 0 422))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_0 2315 1764 (by decide +kernel)) (Block.ok.part holds42_1 0 422 (by decide +kernel)))

theorem holds41_0 : Block.ok 12 data41_0 :=
  Block.pass (b := (Block.part data42_0 0 2315)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_0 0 2315 (by decide +kernel))

theorem holds40_78 : Block.ok 12 data40_78 :=
  Block.pass (b := (Block.part data41_50 2314 1758)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_50 2314 1758 (by decide +kernel))

theorem holds40_77 : Block.ok 12 data40_77 :=
  Block.pass (b := (Block.part data41_50 199 2115)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_50 199 2115 (by decide +kernel))

theorem holds40_76 : Block.ok 12 data40_76 :=
  Block.pass (b := (Block.add (Block.part data41_49 1570 2501) (Block.part data41_50 0 199))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_49 1570 2501 (by decide +kernel)) (Block.ok.part holds41_50 0 199 (by decide +kernel)))

theorem holds40_75 : Block.ok 12 data40_75 :=
  Block.pass (b := (Block.add (Block.part data41_48 3358 713) (Block.part data41_49 0 1570))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_48 3358 713 (by decide +kernel)) (Block.ok.part holds41_49 0 1570 (by decide +kernel)))

theorem holds40_74 : Block.ok 12 data40_74 :=
  Block.pass (b := (Block.part data41_48 1528 1830)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_48 1528 1830 (by decide +kernel))

theorem holds40_73 : Block.ok 12 data40_73 :=
  Block.pass (b := (Block.add (Block.part data41_47 3700 371) (Block.part data41_48 0 1528))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_47 3700 371 (by decide +kernel)) (Block.ok.part holds41_48 0 1528 (by decide +kernel)))

theorem holds40_72 : Block.ok 12 data40_72 :=
  Block.pass (b := (Block.part data41_47 1475 2225)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_47 1475 2225 (by decide +kernel))

theorem holds40_71 : Block.ok 12 data40_71 :=
  Block.pass (b := (Block.add (Block.part data41_46 2847 1224) (Block.part data41_47 0 1475))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_46 2847 1224 (by decide +kernel)) (Block.ok.part holds41_47 0 1475 (by decide +kernel)))

theorem holds40_70 : Block.ok 12 data40_70 :=
  Block.pass (b := (Block.part data41_46 59 2788)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_46 59 2788 (by decide +kernel))

theorem holds40_69 : Block.ok 12 data40_69 :=
  Block.pass (b := (Block.add (Block.part data41_45 1366 2705) (Block.part data41_46 0 59))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_45 1366 2705 (by decide +kernel)) (Block.ok.part holds41_46 0 59 (by decide +kernel)))

theorem holds40_68 : Block.ok 12 data40_68 :=
  Block.pass (b := (Block.add (Block.part data41_44 2778 1293) (Block.part data41_45 0 1366))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_44 2778 1293 (by decide +kernel)) (Block.ok.part holds41_45 0 1366 (by decide +kernel)))

theorem holds40_67 : Block.ok 12 data40_67 :=
  Block.pass (b := (Block.part data41_44 85 2693)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_44 85 2693 (by decide +kernel))

theorem holds40_66 : Block.ok 12 data40_66 :=
  Block.pass (b := (Block.add (Block.part data41_43 1321 2750) (Block.part data41_44 0 85))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_43 1321 2750 (by decide +kernel)) (Block.ok.part holds41_44 0 85 (by decide +kernel)))

theorem holds40_65 : Block.ok 12 data40_65 :=
  Block.pass (b := (Block.add (Block.part data41_42 2807 1264) (Block.part data41_43 0 1321))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_42 2807 1264 (by decide +kernel)) (Block.ok.part holds41_43 0 1321 (by decide +kernel)))

theorem holds40_64 : Block.ok 12 data40_64 :=
  Block.pass (b := (Block.part data41_42 112 2695)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_42 112 2695 (by decide +kernel))

theorem holds40_63 : Block.ok 12 data40_63 :=
  Block.pass (b := (Block.add (Block.part data41_41 1770 2301) (Block.part data41_42 0 112))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_41 1770 2301 (by decide +kernel)) (Block.ok.part holds41_42 0 112 (by decide +kernel)))

theorem holds40_62 : Block.ok 12 data40_62 :=
  Block.pass (b := (Block.add (Block.part data41_40 3251 820) (Block.part data41_41 0 1770))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_40 3251 820 (by decide +kernel)) (Block.ok.part holds41_41 0 1770 (by decide +kernel)))

theorem holds40_61 : Block.ok 12 data40_61 :=
  Block.pass (b := (Block.part data41_40 583 2668)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_40 583 2668 (by decide +kernel))

theorem holds40_60 : Block.ok 12 data40_60 :=
  Block.pass (b := (Block.add (Block.part data41_39 1772 2299) (Block.part data41_40 0 583))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_39 1772 2299 (by decide +kernel)) (Block.ok.part holds41_40 0 583 (by decide +kernel)))

theorem holds40_59 : Block.ok 12 data40_59 :=
  Block.pass (b := (Block.add (Block.part data41_38 2903 1168) (Block.part data41_39 0 1772))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_38 2903 1168 (by decide +kernel)) (Block.ok.part holds41_39 0 1772 (by decide +kernel)))

theorem holds40_58 : Block.ok 12 data40_58 :=
  Block.pass (b := (Block.part data41_38 39 2864)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_38 39 2864 (by decide +kernel))

theorem holds40_57 : Block.ok 12 data40_57 :=
  Block.pass (b := (Block.add (Block.part data41_37 1281 2790) (Block.part data41_38 0 39))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_37 1281 2790 (by decide +kernel)) (Block.ok.part holds41_38 0 39 (by decide +kernel)))

theorem holds40_56 : Block.ok 12 data40_56 :=
  Block.pass (b := (Block.add (Block.part data41_36 2525 1546) (Block.part data41_37 0 1281))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_36 2525 1546 (by decide +kernel)) (Block.ok.part holds41_37 0 1281 (by decide +kernel)))

theorem holds40_55 : Block.ok 12 data40_55 :=
  Block.pass (b := (Block.add (Block.part data41_35 3585 486) (Block.part data41_36 0 2525))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_35 3585 486 (by decide +kernel)) (Block.ok.part holds41_36 0 2525 (by decide +kernel)))
