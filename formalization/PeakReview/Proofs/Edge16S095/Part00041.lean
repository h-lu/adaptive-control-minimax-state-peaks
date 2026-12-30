module

public import PeakReview.Proofs.Edge16S095.Part00034

/-! Terminal root 16. The kernel checks every transition on 166,738 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S095
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_36 3289 676) (Block.part data21_37 0 3652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 3289 676 (by decide +kernel)) (Block.ok.part holds21_37 0 3652 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_35 2974 992) (Block.part data21_36 0 3289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 2974 992 (by decide +kernel)) (Block.ok.part holds21_36 0 3289 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_34 2827 1138) (Block.part data21_35 0 2974))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 2827 1138 (by decide +kernel)) (Block.ok.part holds21_35 0 2974 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_33 2530 1436) (Block.part data21_34 0 2827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 2530 1436 (by decide +kernel)) (Block.ok.part holds21_34 0 2827 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_32 2284 1681) (Block.part data21_33 0 2530))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 2284 1681 (by decide +kernel)) (Block.ok.part holds21_33 0 2530 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_31 2020 1946) (Block.part data21_32 0 2284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 2020 1946 (by decide +kernel)) (Block.ok.part holds21_32 0 2284 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_30 2140 1825) (Block.part data21_31 0 2020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 2140 1825 (by decide +kernel)) (Block.ok.part holds21_31 0 2020 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_29 2252 1713) (Block.part data21_30 0 2140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 2252 1713 (by decide +kernel)) (Block.ok.part holds21_30 0 2140 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_28 2510 1456) (Block.part data21_29 0 2252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 2510 1456 (by decide +kernel)) (Block.ok.part holds21_29 0 2252 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_27 2875 1090) (Block.part data21_28 0 2510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 2875 1090 (by decide +kernel)) (Block.ok.part holds21_28 0 2510 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_26 3261 705) (Block.part data21_27 0 2875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 3261 705 (by decide +kernel)) (Block.ok.part holds21_27 0 2875 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_25 3777 188) (Block.part data21_26 0 3261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 3777 188 (by decide +kernel)) (Block.ok.part holds21_26 0 3261 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.part data21_25 382 3395)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_25 382 3395 (by decide +kernel))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_24 948 3018) (Block.part data21_25 0 382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 948 3018 (by decide +kernel)) (Block.ok.part holds21_25 0 382 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_23 1423 2542) (Block.part data21_24 0 948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 1423 2542 (by decide +kernel)) (Block.ok.part holds21_24 0 948 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_22 1773 2193) (Block.part data21_23 0 1423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 1773 2193 (by decide +kernel)) (Block.ok.part holds21_23 0 1423 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_21 2480 1485) (Block.part data21_22 0 1773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 2480 1485 (by decide +kernel)) (Block.ok.part holds21_22 0 1773 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_20 3277 689) (Block.part data21_21 0 2480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 3277 689 (by decide +kernel)) (Block.ok.part holds21_21 0 2480 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.part data21_20 6 3271)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_20 6 3271 (by decide +kernel))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_19 595 3370) (Block.part data21_20 0 6))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 595 3370 (by decide +kernel)) (Block.ok.part holds21_20 0 6 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_18 1158 2808) (Block.part data21_19 0 595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 1158 2808 (by decide +kernel)) (Block.ok.part holds21_19 0 595 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_17 1472 2493) (Block.part data21_18 0 1158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 1472 2493 (by decide +kernel)) (Block.ok.part holds21_18 0 1158 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_16 1762 2204) (Block.part data21_17 0 1472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 1762 2204 (by decide +kernel)) (Block.ok.part holds21_17 0 1472 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_15 2255 1710) (Block.part data21_16 0 1762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 2255 1710 (by decide +kernel)) (Block.ok.part holds21_16 0 1762 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_14 2849 1117) (Block.part data21_15 0 2255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 2849 1117 (by decide +kernel)) (Block.ok.part holds21_15 0 2255 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_13 3615 350) (Block.part data21_14 0 2849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 3615 350 (by decide +kernel)) (Block.ok.part holds21_14 0 2849 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.part data21_13 393 3222)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_13 393 3222 (by decide +kernel))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_12 1340 2626) (Block.part data21_13 0 393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 1340 2626 (by decide +kernel)) (Block.ok.part holds21_13 0 393 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_11 2141 1824) (Block.part data21_12 0 1340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2141 1824 (by decide +kernel)) (Block.ok.part holds21_12 0 1340 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_10 2847 1119) (Block.part data21_11 0 2141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2847 1119 (by decide +kernel)) (Block.ok.part holds21_11 0 2141 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_9 3535 430) (Block.part data21_10 0 2847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3535 430 (by decide +kernel)) (Block.ok.part holds21_10 0 2847 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.part data21_9 323 3212)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_9 323 3212 (by decide +kernel))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_8 1047 2919) (Block.part data21_9 0 323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1047 2919 (by decide +kernel)) (Block.ok.part holds21_9 0 323 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_7 1714 2251) (Block.part data21_8 0 1047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1714 2251 (by decide +kernel)) (Block.ok.part holds21_8 0 1047 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_6 2489 1477) (Block.part data21_7 0 1714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2489 1477 (by decide +kernel)) (Block.ok.part holds21_7 0 1714 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_5 3145 820) (Block.part data21_6 0 2489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3145 820 (by decide +kernel)) (Block.ok.part holds21_6 0 2489 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 3842 124) (Block.part data21_5 0 3145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3842 124 (by decide +kernel)) (Block.ok.part holds21_5 0 3145 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.part data21_4 700 3142)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_4 700 3142 (by decide +kernel))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 1495 2470) (Block.part data21_4 0 700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1495 2470 (by decide +kernel)) (Block.ok.part holds21_4 0 700 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 2058 1908) (Block.part data21_3 0 1495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2058 1908 (by decide +kernel)) (Block.ok.part holds21_3 0 1495 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2432 1533) (Block.part data21_2 0 2058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2432 1533 (by decide +kernel)) (Block.ok.part holds21_2 0 2058 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3203 762) (Block.part data21_1 0 2432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3203 762 (by decide +kernel)) (Block.ok.part holds21_1 0 2432 (by decide +kernel)))
