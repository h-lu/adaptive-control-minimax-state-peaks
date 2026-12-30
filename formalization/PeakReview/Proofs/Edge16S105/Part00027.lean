module

public import PeakReview.Proofs.Edge16S105.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,167 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S105
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_23 1536 2488) (Block.part data25_24 0 2460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_23 1536 2488 (by decide +kernel)) (Block.ok.part holds25_24 0 2460 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part data25_22 594 3429) (Block.part data25_23 0 1536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_22 594 3429 (by decide +kernel)) (Block.ok.part holds25_23 0 1536 (by decide +kernel)))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_20 3748 276) (Block.add data25_21 (Block.part data25_22 0 594)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_20 3748 276 (by decide +kernel)) (Block.ok.add holds25_21 (Block.ok.part holds25_22 0 594 (by decide +kernel))))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_19 2912 1111) (Block.part data25_20 0 3748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 2912 1111 (by decide +kernel)) (Block.ok.part holds25_20 0 3748 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_18 2050 1973) (Block.part data25_19 0 2912))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_18 2050 1973 (by decide +kernel)) (Block.ok.part holds25_19 0 2912 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_17 1312 2712) (Block.part data25_18 0 2050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_17 1312 2712 (by decide +kernel)) (Block.ok.part holds25_18 0 2050 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_16 528 3495) (Block.part data25_17 0 1312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 528 3495 (by decide +kernel)) (Block.ok.part holds25_17 0 1312 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_14 3650 374) (Block.add data25_15 (Block.part data25_16 0 528)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 3650 374 (by decide +kernel)) (Block.ok.add holds25_15 (Block.ok.part holds25_16 0 528 (by decide +kernel))))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_13 2853 1170) (Block.part data25_14 0 3650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 2853 1170 (by decide +kernel)) (Block.ok.part holds25_14 0 3650 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_12 1852 2171) (Block.part data25_13 0 2853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 1852 2171 (by decide +kernel)) (Block.ok.part holds25_13 0 2853 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_11 785 3239) (Block.part data25_12 0 1852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 785 3239 (by decide +kernel)) (Block.ok.part holds25_12 0 1852 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_9 3865 158) (Block.add data25_10 (Block.part data25_11 0 785)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 3865 158 (by decide +kernel)) (Block.ok.add holds25_10 (Block.ok.part holds25_11 0 785 (by decide +kernel))))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_8 2854 1170) (Block.part data25_9 0 3865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 2854 1170 (by decide +kernel)) (Block.ok.part holds25_9 0 3865 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_7 1863 2160) (Block.part data25_8 0 2854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 1863 2160 (by decide +kernel)) (Block.ok.part holds25_8 0 2854 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_6 884 3139) (Block.part data25_7 0 1863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 884 3139 (by decide +kernel)) (Block.ok.part holds25_7 0 1863 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_5 13 4011) (Block.part data25_6 0 884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 13 4011 (by decide +kernel)) (Block.ok.part holds25_6 0 884 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_3 3108 915) (Block.add data25_4 (Block.part data25_5 0 13)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 3108 915 (by decide +kernel)) (Block.ok.add holds25_4 (Block.ok.part holds25_5 0 13 (by decide +kernel))))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_2 2167 1857) (Block.part data25_3 0 3108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 2167 1857 (by decide +kernel)) (Block.ok.part holds25_3 0 3108 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_1 1149 2874) (Block.part data25_2 0 2167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 1149 2874 (by decide +kernel)) (Block.ok.part holds25_2 0 2167 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 1149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 1149 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.part data24_29 727 3301)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_29 727 3301 (by decide +kernel))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part data24_28 1599 2428) (Block.part data24_29 0 727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_28 1599 2428 (by decide +kernel)) (Block.ok.part holds24_29 0 727 (by decide +kernel)))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part data24_27 2205 1822) (Block.part data24_28 0 1599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_27 2205 1822 (by decide +kernel)) (Block.ok.part holds24_28 0 1599 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_26 2467 1561) (Block.part data24_27 0 2205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_26 2467 1561 (by decide +kernel)) (Block.ok.part holds24_27 0 2205 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part data24_25 2465 1562) (Block.part data24_26 0 2467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 2465 1562 (by decide +kernel)) (Block.ok.part holds24_26 0 2467 (by decide +kernel)))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_24 2559 1468) (Block.part data24_25 0 2465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 2559 1468 (by decide +kernel)) (Block.ok.part holds24_25 0 2465 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_23 2828 1200) (Block.part data24_24 0 2559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 2828 1200 (by decide +kernel)) (Block.ok.part holds24_24 0 2559 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_22 3335 692) (Block.part data24_23 0 2828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 3335 692 (by decide +kernel)) (Block.ok.part holds24_23 0 2828 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_21 3825 202) (Block.part data24_22 0 3335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 3825 202 (by decide +kernel)) (Block.ok.part holds24_22 0 3335 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.part data24_21 35 3790)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_21 35 3790 (by decide +kernel))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_20 189 3838) (Block.part data24_21 0 35))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 189 3838 (by decide +kernel)) (Block.ok.part holds24_21 0 35 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_19 328 3700) (Block.part data24_20 0 189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 328 3700 (by decide +kernel)) (Block.ok.part holds24_20 0 189 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_18 163 3864) (Block.part data24_19 0 328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 163 3864 (by decide +kernel)) (Block.ok.part holds24_19 0 328 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_17 204 3823) (Block.part data24_18 0 163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 204 3823 (by decide +kernel)) (Block.ok.part holds24_18 0 163 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_16 255 3773) (Block.part data24_17 0 204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 255 3773 (by decide +kernel)) (Block.ok.part holds24_17 0 204 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_15 184 3843) (Block.part data24_16 0 255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 184 3843 (by decide +kernel)) (Block.ok.part holds24_16 0 255 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_14 176 3851) (Block.part data24_15 0 184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 176 3851 (by decide +kernel)) (Block.ok.part holds24_15 0 184 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_13 273 3755) (Block.part data24_14 0 176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 273 3755 (by decide +kernel)) (Block.ok.part holds24_14 0 176 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_12 396 3631) (Block.part data24_13 0 273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 396 3631 (by decide +kernel)) (Block.ok.part holds24_13 0 273 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_11 576 3451) (Block.part data24_12 0 396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 576 3451 (by decide +kernel)) (Block.ok.part holds24_12 0 396 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_10 479 3548) (Block.part data24_11 0 576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 479 3548 (by decide +kernel)) (Block.ok.part holds24_11 0 576 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_9 413 3615) (Block.part data24_10 0 479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 413 3615 (by decide +kernel)) (Block.ok.part holds24_10 0 479 (by decide +kernel)))
