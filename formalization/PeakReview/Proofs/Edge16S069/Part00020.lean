module

public import PeakReview.Proofs.Edge16S069.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,784 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_27 332 3644) (Block.part data22_28 0 221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 332 3644 (by decide +kernel)) (Block.ok.part holds22_28 0 221 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_26 413 3563) (Block.part data22_27 0 332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 413 3563 (by decide +kernel)) (Block.ok.part holds22_27 0 332 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_25 376 3600) (Block.part data22_26 0 413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 376 3600 (by decide +kernel)) (Block.ok.part holds22_26 0 413 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_24 556 3420) (Block.part data22_25 0 376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 556 3420 (by decide +kernel)) (Block.ok.part holds22_25 0 376 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_23 910 3067) (Block.part data22_24 0 556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 910 3067 (by decide +kernel)) (Block.ok.part holds22_24 0 556 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_22 1295 2681) (Block.part data22_23 0 910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 1295 2681 (by decide +kernel)) (Block.ok.part holds22_23 0 910 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_21 1793 2183) (Block.part data22_22 0 1295))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 1793 2183 (by decide +kernel)) (Block.ok.part holds22_22 0 1295 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_20 2196 1780) (Block.part data22_21 0 1793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 2196 1780 (by decide +kernel)) (Block.ok.part holds22_21 0 1793 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_19 2504 1472) (Block.part data22_20 0 2196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 2504 1472 (by decide +kernel)) (Block.ok.part holds22_20 0 2196 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_18 2796 1180) (Block.part data22_19 0 2504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 2796 1180 (by decide +kernel)) (Block.ok.part holds22_19 0 2504 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_17 2952 1024) (Block.part data22_18 0 2796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 2952 1024 (by decide +kernel)) (Block.ok.part holds22_18 0 2796 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_16 3167 809) (Block.part data22_17 0 2952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 3167 809 (by decide +kernel)) (Block.ok.part holds22_17 0 2952 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_15 3376 601) (Block.part data22_16 0 3167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 3376 601 (by decide +kernel)) (Block.ok.part holds22_16 0 3167 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_14 3755 221) (Block.part data22_15 0 3376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 3755 221 (by decide +kernel)) (Block.ok.part holds22_15 0 3376 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.part data22_14 137 3618)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_14 137 3618 (by decide +kernel))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_13 424 3552) (Block.part data22_14 0 137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 424 3552 (by decide +kernel)) (Block.ok.part holds22_14 0 137 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_12 817 3159) (Block.part data22_13 0 424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 817 3159 (by decide +kernel)) (Block.ok.part holds22_13 0 424 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_11 1403 2573) (Block.part data22_12 0 817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 1403 2573 (by decide +kernel)) (Block.ok.part holds22_12 0 817 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_10 2144 1832) (Block.part data22_11 0 1403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 2144 1832 (by decide +kernel)) (Block.ok.part holds22_11 0 1403 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_9 2712 1264) (Block.part data22_10 0 2144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 2712 1264 (by decide +kernel)) (Block.ok.part holds22_10 0 2144 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_8 3518 458) (Block.part data22_9 0 2712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 3518 458 (by decide +kernel)) (Block.ok.part holds22_9 0 2712 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.part data22_8 470 3048)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_8 470 3048 (by decide +kernel))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_7 1441 2536) (Block.part data22_8 0 470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 1441 2536 (by decide +kernel)) (Block.ok.part holds22_8 0 470 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_6 2403 1573) (Block.part data22_7 0 1441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 2403 1573 (by decide +kernel)) (Block.ok.part holds22_7 0 1441 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_5 3350 626) (Block.part data22_6 0 2403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 3350 626 (by decide +kernel)) (Block.ok.part holds22_6 0 2403 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.part data22_5 350 3000)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_5 350 3000 (by decide +kernel))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_4 1340 2636) (Block.part data22_5 0 350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1340 2636 (by decide +kernel)) (Block.ok.part holds22_5 0 350 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 2389 1587) (Block.part data22_4 0 1340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2389 1587 (by decide +kernel)) (Block.ok.part holds22_4 0 1340 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 3561 415) (Block.part data22_3 0 2389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3561 415 (by decide +kernel)) (Block.ok.part holds22_3 0 2389 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.part data22_2 674 2887)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 674 2887 (by decide +kernel))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 1856 2120) (Block.part data22_2 0 674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 1856 2120 (by decide +kernel)) (Block.ok.part holds22_2 0 674 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2904 1072) (Block.part data22_1 0 1856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2904 1072 (by decide +kernel)) (Block.ok.part holds22_1 0 1856 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2904)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2904 (by decide +kernel))

theorem holds20_68 : Block.ok 16 data20_68 :=
  Block.pass (b := (Block.part data21_60 835 3166)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_60 835 3166 (by decide +kernel))

theorem holds20_67 : Block.ok 16 data20_67 :=
  Block.pass (b := (Block.add (Block.part data21_59 1366 2635) (Block.part data21_60 0 835))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_59 1366 2635 (by decide +kernel)) (Block.ok.part holds21_60 0 835 (by decide +kernel)))

theorem holds20_66 : Block.ok 16 data20_66 :=
  Block.pass (b := (Block.add (Block.part data21_58 1677 2323) (Block.part data21_59 0 1366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_58 1677 2323 (by decide +kernel)) (Block.ok.part holds21_59 0 1366 (by decide +kernel)))

theorem holds20_65 : Block.ok 16 data20_65 :=
  Block.pass (b := (Block.add (Block.part data21_57 1925 2076) (Block.part data21_58 0 1677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_57 1925 2076 (by decide +kernel)) (Block.ok.part holds21_58 0 1677 (by decide +kernel)))

theorem holds20_64 : Block.ok 16 data20_64 :=
  Block.pass (b := (Block.add (Block.part data21_56 2285 1716) (Block.part data21_57 0 1925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_56 2285 1716 (by decide +kernel)) (Block.ok.part holds21_57 0 1925 (by decide +kernel)))

theorem holds20_63 : Block.ok 16 data20_63 :=
  Block.pass (b := (Block.add (Block.part data21_55 2426 1574) (Block.part data21_56 0 2285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_55 2426 1574 (by decide +kernel)) (Block.ok.part holds21_56 0 2285 (by decide +kernel)))

theorem holds20_62 : Block.ok 16 data20_62 :=
  Block.pass (b := (Block.add (Block.part data21_54 2472 1529) (Block.part data21_55 0 2426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_54 2472 1529 (by decide +kernel)) (Block.ok.part holds21_55 0 2426 (by decide +kernel)))

theorem holds20_61 : Block.ok 16 data20_61 :=
  Block.pass (b := (Block.add (Block.part data21_53 2717 1284) (Block.part data21_54 0 2472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_53 2717 1284 (by decide +kernel)) (Block.ok.part holds21_54 0 2472 (by decide +kernel)))

theorem holds20_60 : Block.ok 16 data20_60 :=
  Block.pass (b := (Block.add (Block.part data21_52 3007 993) (Block.part data21_53 0 2717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_52 3007 993 (by decide +kernel)) (Block.ok.part holds21_53 0 2717 (by decide +kernel)))
