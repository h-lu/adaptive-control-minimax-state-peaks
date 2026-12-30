module

public import PeakReview.Proofs.Press8.Part00247

/-! Terminal root 8. The kernel checks every transition on 169,083 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds30_35 : Block.ok 8 data30_35 :=
  Block.pass (b := (Block.add (Block.part data31_41 1402 2643) (Block.part data31_42 0 2357))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_41 1402 2643 (by decide +kernel)) (Block.ok.part holds31_42 0 2357 (by decide +kernel)))

theorem holds30_34 : Block.ok 8 data30_34 :=
  Block.pass (b := (Block.add (Block.part data31_40 464 3582) (Block.part data31_41 0 1402))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_40 464 3582 (by decide +kernel)) (Block.ok.part holds31_41 0 1402 (by decide +kernel)))

theorem holds30_33 : Block.ok 8 data30_33 :=
  Block.pass (b := (Block.add (Block.part data31_38 3573 472) (Block.add data31_39 (Block.part data31_40 0 464)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_38 3573 472 (by decide +kernel)) (Block.ok.add holds31_39 (Block.ok.part holds31_40 0 464 (by decide +kernel))))

theorem holds30_32 : Block.ok 8 data30_32 :=
  Block.pass (b := (Block.add (Block.part data31_37 2754 1291) (Block.part data31_38 0 3573))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_37 2754 1291 (by decide +kernel)) (Block.ok.part holds31_38 0 3573 (by decide +kernel)))

theorem holds30_31 : Block.ok 8 data30_31 :=
  Block.pass (b := (Block.add (Block.part data31_36 2052 1993) (Block.part data31_37 0 2754))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_36 2052 1993 (by decide +kernel)) (Block.ok.part holds31_37 0 2754 (by decide +kernel)))

theorem holds30_30 : Block.ok 8 data30_30 :=
  Block.pass (b := (Block.add (Block.part data31_35 1273 2772) (Block.part data31_36 0 2052))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_35 1273 2772 (by decide +kernel)) (Block.ok.part holds31_36 0 2052 (by decide +kernel)))

theorem holds30_29 : Block.ok 8 data30_29 :=
  Block.pass (b := (Block.add (Block.part data31_34 404 3641) (Block.part data31_35 0 1273))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_34 404 3641 (by decide +kernel)) (Block.ok.part holds31_35 0 1273 (by decide +kernel)))

theorem holds30_28 : Block.ok 8 data30_28 :=
  Block.pass (b := (Block.add (Block.part data31_32 3559 486) (Block.add data31_33 (Block.part data31_34 0 404)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_32 3559 486 (by decide +kernel)) (Block.ok.add holds31_33 (Block.ok.part holds31_34 0 404 (by decide +kernel))))

theorem holds30_27 : Block.ok 8 data30_27 :=
  Block.pass (b := (Block.add (Block.part data31_31 2668 1377) (Block.part data31_32 0 3559))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_31 2668 1377 (by decide +kernel)) (Block.ok.part holds31_32 0 3559 (by decide +kernel)))

theorem holds30_26 : Block.ok 8 data30_26 :=
  Block.pass (b := (Block.add (Block.part data31_30 1718 2327) (Block.part data31_31 0 2668))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_30 1718 2327 (by decide +kernel)) (Block.ok.part holds31_31 0 2668 (by decide +kernel)))

theorem holds30_25 : Block.ok 8 data30_25 :=
  Block.pass (b := (Block.add (Block.part data31_29 944 3101) (Block.part data31_30 0 1718))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_29 944 3101 (by decide +kernel)) (Block.ok.part holds31_30 0 1718 (by decide +kernel)))

theorem holds30_24 : Block.ok 8 data30_24 :=
  Block.pass (b := (Block.add (Block.part data31_28 181 3864) (Block.part data31_29 0 944))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_28 181 3864 (by decide +kernel)) (Block.ok.part holds31_29 0 944 (by decide +kernel)))

theorem holds30_23 : Block.ok 8 data30_23 :=
  Block.pass (b := (Block.add (Block.part data31_26 3455 590) (Block.add data31_27 (Block.part data31_28 0 181)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_26 3455 590 (by decide +kernel)) (Block.ok.add holds31_27 (Block.ok.part holds31_28 0 181 (by decide +kernel))))

theorem holds30_22 : Block.ok 8 data30_22 :=
  Block.pass (b := (Block.add (Block.part data31_25 2723 1322) (Block.part data31_26 0 3455))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_25 2723 1322 (by decide +kernel)) (Block.ok.part holds31_26 0 3455 (by decide +kernel)))

theorem holds30_21 : Block.ok 8 data30_21 :=
  Block.pass (b := (Block.add (Block.part data31_24 1935 2110) (Block.part data31_25 0 2723))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_24 1935 2110 (by decide +kernel)) (Block.ok.part holds31_25 0 2723 (by decide +kernel)))

theorem holds30_20 : Block.ok 8 data30_20 :=
  Block.pass (b := (Block.add (Block.part data31_23 1204 2841) (Block.part data31_24 0 1935))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_23 1204 2841 (by decide +kernel)) (Block.ok.part holds31_24 0 1935 (by decide +kernel)))

theorem holds30_19 : Block.ok 8 data30_19 :=
  Block.pass (b := (Block.add (Block.part data31_22 445 3600) (Block.part data31_23 0 1204))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_22 445 3600 (by decide +kernel)) (Block.ok.part holds31_23 0 1204 (by decide +kernel)))

theorem holds30_18 : Block.ok 8 data30_18 :=
  Block.pass (b := (Block.add (Block.part data31_20 3551 495) (Block.add data31_21 (Block.part data31_22 0 445)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_20 3551 495 (by decide +kernel)) (Block.ok.add holds31_21 (Block.ok.part holds31_22 0 445 (by decide +kernel))))

theorem holds30_17 : Block.ok 8 data30_17 :=
  Block.pass (b := (Block.add (Block.part data31_19 2660 1385) (Block.part data31_20 0 3551))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_19 2660 1385 (by decide +kernel)) (Block.ok.part holds31_20 0 3551 (by decide +kernel)))

theorem holds30_16 : Block.ok 8 data30_16 :=
  Block.pass (b := (Block.add (Block.part data31_18 1806 2239) (Block.part data31_19 0 2660))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_18 1806 2239 (by decide +kernel)) (Block.ok.part holds31_19 0 2660 (by decide +kernel)))

theorem holds30_15 : Block.ok 8 data30_15 :=
  Block.pass (b := (Block.add (Block.part data31_17 1013 3032) (Block.part data31_18 0 1806))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_17 1013 3032 (by decide +kernel)) (Block.ok.part holds31_18 0 1806 (by decide +kernel)))

theorem holds30_14 : Block.ok 8 data30_14 :=
  Block.pass (b := (Block.add (Block.part data31_16 233 3812) (Block.part data31_17 0 1013))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_16 233 3812 (by decide +kernel)) (Block.ok.part holds31_17 0 1013 (by decide +kernel)))

theorem holds30_13 : Block.ok 8 data30_13 :=
  Block.pass (b := (Block.add (Block.part data31_14 3557 488) (Block.add data31_15 (Block.part data31_16 0 233)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_14 3557 488 (by decide +kernel)) (Block.ok.add holds31_15 (Block.ok.part holds31_16 0 233 (by decide +kernel))))

theorem holds30_12 : Block.ok 8 data30_12 :=
  Block.pass (b := (Block.add (Block.part data31_13 2780 1266) (Block.part data31_14 0 3557))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_13 2780 1266 (by decide +kernel)) (Block.ok.part holds31_14 0 3557 (by decide +kernel)))

theorem holds30_11 : Block.ok 8 data30_11 :=
  Block.pass (b := (Block.add (Block.part data31_12 2077 1968) (Block.part data31_13 0 2780))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_12 2077 1968 (by decide +kernel)) (Block.ok.part holds31_13 0 2780 (by decide +kernel)))

theorem holds30_10 : Block.ok 8 data30_10 :=
  Block.pass (b := (Block.add (Block.part data31_11 1374 2671) (Block.part data31_12 0 2077))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_11 1374 2671 (by decide +kernel)) (Block.ok.part holds31_12 0 2077 (by decide +kernel)))

theorem holds30_9 : Block.ok 8 data30_9 :=
  Block.pass (b := (Block.add (Block.part data31_10 610 3435) (Block.part data31_11 0 1374))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_10 610 3435 (by decide +kernel)) (Block.ok.part holds31_11 0 1374 (by decide +kernel)))

theorem holds30_8 : Block.ok 8 data30_8 :=
  Block.pass (b := (Block.add (Block.part data31_8 3994 51) (Block.add data31_9 (Block.part data31_10 0 610)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_8 3994 51 (by decide +kernel)) (Block.ok.add holds31_9 (Block.ok.part holds31_10 0 610 (by decide +kernel))))

theorem holds30_7 : Block.ok 8 data30_7 :=
  Block.pass (b := (Block.add (Block.part data31_7 3445 600) (Block.part data31_8 0 3994))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_7 3445 600 (by decide +kernel)) (Block.ok.part holds31_8 0 3994 (by decide +kernel)))

theorem holds30_6 : Block.ok 8 data30_6 :=
  Block.pass (b := (Block.add (Block.part data31_6 2879 1167) (Block.part data31_7 0 3445))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_6 2879 1167 (by decide +kernel)) (Block.ok.part holds31_7 0 3445 (by decide +kernel)))

theorem holds30_5 : Block.ok 8 data30_5 :=
  Block.pass (b := (Block.add (Block.part data31_5 2284 1761) (Block.part data31_6 0 2879))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_5 2284 1761 (by decide +kernel)) (Block.ok.part holds31_6 0 2879 (by decide +kernel)))

theorem holds30_4 : Block.ok 8 data30_4 :=
  Block.pass (b := (Block.add (Block.part data31_4 1793 2252) (Block.part data31_5 0 2284))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_4 1793 2252 (by decide +kernel)) (Block.ok.part holds31_5 0 2284 (by decide +kernel)))

theorem holds30_3 : Block.ok 8 data30_3 :=
  Block.pass (b := (Block.add (Block.part data31_3 1340 2705) (Block.part data31_4 0 1793))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_3 1340 2705 (by decide +kernel)) (Block.ok.part holds31_4 0 1793 (by decide +kernel)))

theorem holds30_2 : Block.ok 8 data30_2 :=
  Block.pass (b := (Block.add (Block.part data31_2 862 3183) (Block.part data31_3 0 1340))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_2 862 3183 (by decide +kernel)) (Block.ok.part holds31_3 0 1340 (by decide +kernel)))

theorem holds30_1 : Block.ok 8 data30_1 :=
  Block.pass (b := (Block.add (Block.part data31_1 392 3653) (Block.part data31_2 0 862))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_1 392 3653 (by decide +kernel)) (Block.ok.part holds31_2 0 862 (by decide +kernel)))

theorem holds30_0 : Block.ok 8 data30_0 :=
  Block.pass (b := (Block.add data31_0 (Block.part data31_1 0 392))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds31_0 (Block.ok.part holds31_1 0 392 (by decide +kernel)))

theorem holds29_41 : Block.ok 8 data29_41 :=
  Block.pass (b := (Block.add (Block.part data30_49 2930 1086) data30_50)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_49 2930 1086 (by decide +kernel)) holds30_50)

theorem holds29_40 : Block.ok 8 data29_40 :=
  Block.pass (b := (Block.add (Block.part data30_48 1862 2154) (Block.part data30_49 0 2930))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_48 1862 2154 (by decide +kernel)) (Block.ok.part holds30_49 0 2930 (by decide +kernel)))

theorem holds29_39 : Block.ok 8 data29_39 :=
  Block.pass (b := (Block.add (Block.part data30_47 672 3344) (Block.part data30_48 0 1862))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_47 672 3344 (by decide +kernel)) (Block.ok.part holds30_48 0 1862 (by decide +kernel)))

theorem holds29_38 : Block.ok 8 data29_38 :=
  Block.pass (b := (Block.add (Block.part data30_45 3518 498) (Block.add data30_46 (Block.part data30_47 0 672)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_45 3518 498 (by decide +kernel)) (Block.ok.add holds30_46 (Block.ok.part holds30_47 0 672 (by decide +kernel))))

theorem holds29_37 : Block.ok 8 data29_37 :=
  Block.pass (b := (Block.add (Block.part data30_44 2308 1708) (Block.part data30_45 0 3518))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_44 2308 1708 (by decide +kernel)) (Block.ok.part holds30_45 0 3518 (by decide +kernel)))

theorem holds29_36 : Block.ok 8 data29_36 :=
  Block.pass (b := (Block.add (Block.part data30_43 1253 2763) (Block.part data30_44 0 2308))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_43 1253 2763 (by decide +kernel)) (Block.ok.part holds30_44 0 2308 (by decide +kernel)))
