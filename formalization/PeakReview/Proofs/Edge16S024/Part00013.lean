module

public import PeakReview.Proofs.Edge16S024.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,218 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S024
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_3 3332 523) (Block.part data26_4 0 1595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 3332 523 (by decide +kernel)) (Block.ok.part holds26_4 0 1595 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.part data26_3 1286 2046)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_3 1286 2046 (by decide +kernel))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_2 2907 949) (Block.part data26_3 0 1286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 2907 949 (by decide +kernel)) (Block.ok.part holds26_3 0 1286 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.part data26_2 393 2514)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_2 393 2514 (by decide +kernel))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_1 1628 2228) (Block.part data26_2 0 393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 1628 2228 (by decide +kernel)) (Block.ok.part holds26_2 0 393 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 2799 1056) (Block.part data26_1 0 1628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 2799 1056 (by decide +kernel)) (Block.ok.part holds26_1 0 1628 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 2799)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 2799 (by decide +kernel))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.part data25_22 634 3254)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_22 634 3254 (by decide +kernel))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part data25_21 1212 2676) (Block.part data25_22 0 634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_21 1212 2676 (by decide +kernel)) (Block.ok.part holds25_22 0 634 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_20 1856 2031) (Block.part data25_21 0 1212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_20 1856 2031 (by decide +kernel)) (Block.ok.part holds25_21 0 1212 (by decide +kernel)))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_19 2467 1421) (Block.part data25_20 0 1856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 2467 1421 (by decide +kernel)) (Block.ok.part holds25_20 0 1856 (by decide +kernel)))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_18 2712 1175) (Block.part data25_19 0 2467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_18 2712 1175 (by decide +kernel)) (Block.ok.part holds25_19 0 2467 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_17 3058 830) (Block.part data25_18 0 2712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_17 3058 830 (by decide +kernel)) (Block.ok.part holds25_18 0 2712 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_16 3486 401) (Block.part data25_17 0 3058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 3486 401 (by decide +kernel)) (Block.ok.part holds25_17 0 3058 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.part data25_16 115 3371)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_16 115 3371 (by decide +kernel))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_15 618 3270) (Block.part data25_16 0 115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 618 3270 (by decide +kernel)) (Block.ok.part holds25_16 0 115 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_14 992 2895) (Block.part data25_15 0 618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 992 2895 (by decide +kernel)) (Block.ok.part holds25_15 0 618 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_13 1317 2571) (Block.part data25_14 0 992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 1317 2571 (by decide +kernel)) (Block.ok.part holds25_14 0 992 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_12 1548 2339) (Block.part data25_13 0 1317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 1548 2339 (by decide +kernel)) (Block.ok.part holds25_13 0 1317 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_11 1862 2026) (Block.part data25_12 0 1548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 1862 2026 (by decide +kernel)) (Block.ok.part holds25_12 0 1548 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_10 2216 1671) (Block.part data25_11 0 1862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 2216 1671 (by decide +kernel)) (Block.ok.part holds25_11 0 1862 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_9 2654 1234) (Block.part data25_10 0 2216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 2654 1234 (by decide +kernel)) (Block.ok.part holds25_10 0 2216 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_8 2949 938) (Block.part data25_9 0 2654))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 2949 938 (by decide +kernel)) (Block.ok.part holds25_9 0 2654 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_7 3412 476) (Block.part data25_8 0 2949))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 3412 476 (by decide +kernel)) (Block.ok.part holds25_8 0 2949 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.part data25_7 132 3280)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_7 132 3280 (by decide +kernel))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_6 782 3105) (Block.part data25_7 0 132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 782 3105 (by decide +kernel)) (Block.ok.part holds25_7 0 132 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_5 1401 2487) (Block.part data25_6 0 782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 1401 2487 (by decide +kernel)) (Block.ok.part holds25_6 0 782 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_4 2079 1808) (Block.part data25_5 0 1401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 2079 1808 (by decide +kernel)) (Block.ok.part holds25_5 0 1401 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_3 2517 1371) (Block.part data25_4 0 2079))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 2517 1371 (by decide +kernel)) (Block.ok.part holds25_4 0 2079 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 2843 1044) (Block.part data25_3 0 2517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 2843 1044 (by decide +kernel)) (Block.ok.part holds25_3 0 2517 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 3170 718) (Block.part data25_2 0 2843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 3170 718 (by decide +kernel)) (Block.ok.part holds25_2 0 2843 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 3542 345) (Block.part data25_1 0 3170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 3542 345 (by decide +kernel)) (Block.ok.part holds25_1 0 3170 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 3542)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 3542 (by decide +kernel))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.part data24_25 1007 2958)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_25 1007 2958 (by decide +kernel))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_24 1924 2040) (Block.part data24_25 0 1007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 1924 2040 (by decide +kernel)) (Block.ok.part holds24_25 0 1007 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_23 2539 1425) (Block.part data24_24 0 1924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 2539 1425 (by decide +kernel)) (Block.ok.part holds24_24 0 1924 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_22 3219 745) (Block.part data24_23 0 2539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 3219 745 (by decide +kernel)) (Block.ok.part holds24_23 0 2539 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_21 3961 4) (Block.part data24_22 0 3219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 3961 4 (by decide +kernel)) (Block.ok.part holds24_22 0 3219 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.part data24_21 469 3492)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_21 469 3492 (by decide +kernel))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_20 672 3292) (Block.part data24_21 0 469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 672 3292 (by decide +kernel)) (Block.ok.part holds24_21 0 469 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_19 800 3164) (Block.part data24_20 0 672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 800 3164 (by decide +kernel)) (Block.ok.part holds24_20 0 672 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_18 997 2967) (Block.part data24_19 0 800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 997 2967 (by decide +kernel)) (Block.ok.part holds24_19 0 800 (by decide +kernel)))
