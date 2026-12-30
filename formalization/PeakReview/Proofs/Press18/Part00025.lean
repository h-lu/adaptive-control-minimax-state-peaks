module

public import PeakReview.Proofs.Press18.Part00019

/-! Terminal root 18. The kernel checks every transition on 146,105 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press18
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds31_2 : Block.ok 18 data31_2 :=
  Block.pass (b := (Block.add (Block.part data32_1 1693 2386) (Block.part data32_2 0 711))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_1 1693 2386 (by decide +kernel)) (Block.ok.part holds32_2 0 711 (by decide +kernel)))

theorem holds31_1 : Block.ok 18 data31_1 :=
  Block.pass (b := (Block.add (Block.part data32_0 2736 1342) (Block.part data32_1 0 1693))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_0 2736 1342 (by decide +kernel)) (Block.ok.part holds32_1 0 1693 (by decide +kernel)))

theorem holds31_0 : Block.ok 18 data31_0 :=
  Block.pass (b := (Block.part data32_0 0 2736)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_0 0 2736 (by decide +kernel))

theorem holds30_27 : Block.ok 18 data30_27 :=
  Block.pass (b := (Block.part data31_21 708 3292)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_21 708 3292 (by decide +kernel))

theorem holds30_26 : Block.ok 18 data30_26 :=
  Block.pass (b := (Block.add (Block.part data31_20 1344 2655) (Block.part data31_21 0 708))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_20 1344 2655 (by decide +kernel)) (Block.ok.part holds31_21 0 708 (by decide +kernel)))

theorem holds30_25 : Block.ok 18 data30_25 :=
  Block.pass (b := (Block.add (Block.part data31_19 2123 1877) (Block.part data31_20 0 1344))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_19 2123 1877 (by decide +kernel)) (Block.ok.part holds31_20 0 1344 (by decide +kernel)))

theorem holds30_24 : Block.ok 18 data30_24 :=
  Block.pass (b := (Block.add (Block.part data31_18 2941 1058) (Block.part data31_19 0 2123))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_18 2941 1058 (by decide +kernel)) (Block.ok.part holds31_19 0 2123 (by decide +kernel)))

theorem holds30_23 : Block.ok 18 data30_23 :=
  Block.pass (b := (Block.add (Block.part data31_17 3714 286) (Block.part data31_18 0 2941))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_17 3714 286 (by decide +kernel)) (Block.ok.part holds31_18 0 2941 (by decide +kernel)))

theorem holds30_22 : Block.ok 18 data30_22 :=
  Block.pass (b := (Block.part data31_17 329 3385)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_17 329 3385 (by decide +kernel))

theorem holds30_21 : Block.ok 18 data30_21 :=
  Block.pass (b := (Block.add (Block.part data31_16 878 3121) (Block.part data31_17 0 329))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_16 878 3121 (by decide +kernel)) (Block.ok.part holds31_17 0 329 (by decide +kernel)))

theorem holds30_20 : Block.ok 18 data30_20 :=
  Block.pass (b := (Block.add (Block.part data31_15 1671 2329) (Block.part data31_16 0 878))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_15 1671 2329 (by decide +kernel)) (Block.ok.part holds31_16 0 878 (by decide +kernel)))

theorem holds30_19 : Block.ok 18 data30_19 :=
  Block.pass (b := (Block.add (Block.part data31_14 2435 1564) (Block.part data31_15 0 1671))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_14 2435 1564 (by decide +kernel)) (Block.ok.part holds31_15 0 1671 (by decide +kernel)))

theorem holds30_18 : Block.ok 18 data30_18 :=
  Block.pass (b := (Block.add (Block.part data31_13 3234 766) (Block.part data31_14 0 2435))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_13 3234 766 (by decide +kernel)) (Block.ok.part holds31_14 0 2435 (by decide +kernel)))

theorem holds30_17 : Block.ok 18 data30_17 :=
  Block.pass (b := (Block.part data31_13 21 3213)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_13 21 3213 (by decide +kernel))

theorem holds30_16 : Block.ok 18 data30_16 :=
  Block.pass (b := (Block.add (Block.part data31_12 950 3049) (Block.part data31_13 0 21))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_12 950 3049 (by decide +kernel)) (Block.ok.part holds31_13 0 21 (by decide +kernel)))

theorem holds30_15 : Block.ok 18 data30_15 :=
  Block.pass (b := (Block.add (Block.part data31_11 1925 2074) (Block.part data31_12 0 950))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_11 1925 2074 (by decide +kernel)) (Block.ok.part holds31_12 0 950 (by decide +kernel)))

theorem holds30_14 : Block.ok 18 data30_14 :=
  Block.pass (b := (Block.add (Block.part data31_10 2851 1149) (Block.part data31_11 0 1925))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_10 2851 1149 (by decide +kernel)) (Block.ok.part holds31_11 0 1925 (by decide +kernel)))

theorem holds30_13 : Block.ok 18 data30_13 :=
  Block.pass (b := (Block.add (Block.part data31_9 3759 240) (Block.part data31_10 0 2851))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_9 3759 240 (by decide +kernel)) (Block.ok.part holds31_10 0 2851 (by decide +kernel)))

theorem holds30_12 : Block.ok 18 data30_12 :=
  Block.pass (b := (Block.part data31_9 639 3120)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_9 639 3120 (by decide +kernel))

theorem holds30_11 : Block.ok 18 data30_11 :=
  Block.pass (b := (Block.add (Block.part data31_8 1640 2360) (Block.part data31_9 0 639))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_8 1640 2360 (by decide +kernel)) (Block.ok.part holds31_9 0 639 (by decide +kernel)))

theorem holds30_10 : Block.ok 18 data30_10 :=
  Block.pass (b := (Block.add (Block.part data31_7 2674 1325) (Block.part data31_8 0 1640))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_7 2674 1325 (by decide +kernel)) (Block.ok.part holds31_8 0 1640 (by decide +kernel)))

theorem holds30_9 : Block.ok 18 data30_9 :=
  Block.pass (b := (Block.add (Block.part data31_6 3726 274) (Block.part data31_7 0 2674))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_6 3726 274 (by decide +kernel)) (Block.ok.part holds31_7 0 2674 (by decide +kernel)))

theorem holds30_8 : Block.ok 18 data30_8 :=
  Block.pass (b := (Block.part data31_6 690 3036)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_6 690 3036 (by decide +kernel))

theorem holds30_7 : Block.ok 18 data30_7 :=
  Block.pass (b := (Block.add (Block.part data31_5 1391 2608) (Block.part data31_6 0 690))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_5 1391 2608 (by decide +kernel)) (Block.ok.part holds31_6 0 690 (by decide +kernel)))

theorem holds30_6 : Block.ok 18 data30_6 :=
  Block.pass (b := (Block.add (Block.part data31_4 2061 1939) (Block.part data31_5 0 1391))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_4 2061 1939 (by decide +kernel)) (Block.ok.part holds31_5 0 1391 (by decide +kernel)))

theorem holds30_5 : Block.ok 18 data30_5 :=
  Block.pass (b := (Block.add (Block.part data31_3 2918 1081) (Block.part data31_4 0 2061))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_3 2918 1081 (by decide +kernel)) (Block.ok.part holds31_4 0 2061 (by decide +kernel)))

theorem holds30_4 : Block.ok 18 data30_4 :=
  Block.pass (b := (Block.add (Block.part data31_2 3809 191) (Block.part data31_3 0 2918))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_2 3809 191 (by decide +kernel)) (Block.ok.part holds31_3 0 2918 (by decide +kernel)))

theorem holds30_3 : Block.ok 18 data30_3 :=
  Block.pass (b := (Block.part data31_2 564 3245)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_2 564 3245 (by decide +kernel))

theorem holds30_2 : Block.ok 18 data30_2 :=
  Block.pass (b := (Block.add (Block.part data31_1 1490 2509) (Block.part data31_2 0 564))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_1 1490 2509 (by decide +kernel)) (Block.ok.part holds31_2 0 564 (by decide +kernel)))

theorem holds30_1 : Block.ok 18 data30_1 :=
  Block.pass (b := (Block.add (Block.part data31_0 2586 1413) (Block.part data31_1 0 1490))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_0 2586 1413 (by decide +kernel)) (Block.ok.part holds31_1 0 1490 (by decide +kernel)))

theorem holds30_0 : Block.ok 18 data30_0 :=
  Block.pass (b := (Block.part data31_0 0 2586)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 0 2586 (by decide +kernel))

theorem holds29_31 : Block.ok 18 data29_31 :=
  Block.pass (b := (Block.part data30_27 865 3203)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_27 865 3203 (by decide +kernel))

theorem holds29_30 : Block.ok 18 data29_30 :=
  Block.pass (b := (Block.add (Block.part data30_26 1461 2606) (Block.part data30_27 0 865))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_26 1461 2606 (by decide +kernel)) (Block.ok.part holds30_27 0 865 (by decide +kernel)))

theorem holds29_29 : Block.ok 18 data29_29 :=
  Block.pass (b := (Block.add (Block.part data30_25 1911 2157) (Block.part data30_26 0 1461))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_25 1911 2157 (by decide +kernel)) (Block.ok.part holds30_26 0 1461 (by decide +kernel)))

theorem holds29_28 : Block.ok 18 data29_28 :=
  Block.pass (b := (Block.add (Block.part data30_24 2487 1580) (Block.part data30_25 0 1911))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_24 2487 1580 (by decide +kernel)) (Block.ok.part holds30_25 0 1911 (by decide +kernel)))

theorem holds29_27 : Block.ok 18 data29_27 :=
  Block.pass (b := (Block.add (Block.part data30_23 3007 1061) (Block.part data30_24 0 2487))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_23 3007 1061 (by decide +kernel)) (Block.ok.part holds30_24 0 2487 (by decide +kernel)))
