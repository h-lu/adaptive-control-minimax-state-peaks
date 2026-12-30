module

public import PeakReview.Proofs.Edge16S084S006.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,856 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_7 1583 2346) (Block.part data6_8 0 871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 1583 2346 (by decide +kernel)) (Block.ok.part holds6_8 0 871 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_6 2402 1527) (Block.part data6_7 0 1583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2402 1527 (by decide +kernel)) (Block.ok.part holds6_7 0 1583 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_5 3295 634) (Block.part data6_6 0 2402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 3295 634 (by decide +kernel)) (Block.ok.part holds6_6 0 2402 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.part data6_5 208 3087)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 208 3087 (by decide +kernel))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_4 1169 2760) (Block.part data6_5 0 208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 1169 2760 (by decide +kernel)) (Block.ok.part holds6_5 0 208 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_3 2286 1643) (Block.part data6_4 0 1169))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2286 1643 (by decide +kernel)) (Block.ok.part holds6_4 0 1169 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_2 3391 538) (Block.part data6_3 0 2286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 3391 538 (by decide +kernel)) (Block.ok.part holds6_3 0 2286 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_2 369 3022)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 369 3022 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 1377 2552) (Block.part data6_2 0 369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1377 2552 (by decide +kernel)) (Block.ok.part holds6_2 0 369 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2612 1317) (Block.part data6_1 0 1377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2612 1317 (by decide +kernel)) (Block.ok.part holds6_1 0 1377 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2612)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2612 (by decide +kernel))

theorem holds4_21 : Block.ok 16 data4_21 :=
  Block.pass (b := (Block.add (Block.part data5_21 3296 614) data5_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 3296 614 (by decide +kernel)) holds5_22)

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_20 2705 1205) (Block.part data5_21 0 3296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 2705 1205 (by decide +kernel)) (Block.ok.part holds5_21 0 3296 (by decide +kernel)))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_19 2306 1603) (Block.part data5_20 0 2705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 2306 1603 (by decide +kernel)) (Block.ok.part holds5_20 0 2705 (by decide +kernel)))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_18 1972 1938) (Block.part data5_19 0 2306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 1972 1938 (by decide +kernel)) (Block.ok.part holds5_19 0 2306 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_17 1905 2005) (Block.part data5_18 0 1972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 1905 2005 (by decide +kernel)) (Block.ok.part holds5_18 0 1972 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_16 1834 2076) (Block.part data5_17 0 1905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 1834 2076 (by decide +kernel)) (Block.ok.part holds5_17 0 1905 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_15 1863 2046) (Block.part data5_16 0 1834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 1863 2046 (by decide +kernel)) (Block.ok.part holds5_16 0 1834 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_14 1662 2248) (Block.part data5_15 0 1863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 1662 2248 (by decide +kernel)) (Block.ok.part holds5_15 0 1863 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_13 1512 2398) (Block.part data5_14 0 1662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 1512 2398 (by decide +kernel)) (Block.ok.part holds5_14 0 1662 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_12 1376 2534) (Block.part data5_13 0 1512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 1376 2534 (by decide +kernel)) (Block.ok.part holds5_13 0 1512 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_11 1285 2624) (Block.part data5_12 0 1376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 1285 2624 (by decide +kernel)) (Block.ok.part holds5_12 0 1376 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_10 1166 2744) (Block.part data5_11 0 1285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 1166 2744 (by decide +kernel)) (Block.ok.part holds5_11 0 1285 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_9 1105 2805) (Block.part data5_10 0 1166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 1105 2805 (by decide +kernel)) (Block.ok.part holds5_10 0 1166 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_8 858 3052) (Block.part data5_9 0 1105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 858 3052 (by decide +kernel)) (Block.ok.part holds5_9 0 1105 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_7 714 3195) (Block.part data5_8 0 858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 714 3195 (by decide +kernel)) (Block.ok.part holds5_8 0 858 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_6 600 3310) (Block.part data5_7 0 714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 600 3310 (by decide +kernel)) (Block.ok.part holds5_7 0 714 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_5 389 3521) (Block.part data5_6 0 600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 389 3521 (by decide +kernel)) (Block.ok.part holds5_6 0 600 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 169 3741) (Block.part data5_5 0 389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 169 3741 (by decide +kernel)) (Block.ok.part holds5_5 0 389 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 21 3888) (Block.part data5_4 0 169))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 21 3888 (by decide +kernel)) (Block.ok.part holds5_4 0 169 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 3889 21) (Block.add data5_2 (Block.part data5_3 0 21)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3889 21 (by decide +kernel)) (Block.ok.add holds5_2 (Block.ok.part holds5_3 0 21 (by decide +kernel))))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 3877 32) (Block.part data5_1 0 3889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3877 32 (by decide +kernel)) (Block.ok.part holds5_1 0 3889 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 3877)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 3877 (by decide +kernel))

theorem holds3_18 : Block.ok 16 data3_18 :=
  Block.pass (b := (Block.add (Block.part data4_20 3151 845) data4_21)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_20 3151 845 (by decide +kernel)) holds4_21)

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.add (Block.part data4_19 2344 1653) (Block.part data4_20 0 3151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_19 2344 1653 (by decide +kernel)) (Block.ok.part holds4_20 0 3151 (by decide +kernel)))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_18 1673 2323) (Block.part data4_19 0 2344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 1673 2323 (by decide +kernel)) (Block.ok.part holds4_19 0 2344 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_17 940 3057) (Block.part data4_18 0 1673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 940 3057 (by decide +kernel)) (Block.ok.part holds4_18 0 1673 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_16 381 3615) (Block.part data4_17 0 940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 381 3615 (by decide +kernel)) (Block.ok.part holds4_17 0 940 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_14 3911 85) (Block.add data4_15 (Block.part data4_16 0 381)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 3911 85 (by decide +kernel)) (Block.ok.add holds4_15 (Block.ok.part holds4_16 0 381 (by decide +kernel))))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_13 3410 587) (Block.part data4_14 0 3911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 3410 587 (by decide +kernel)) (Block.ok.part holds4_14 0 3911 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_12 2850 1146) (Block.part data4_13 0 3410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 2850 1146 (by decide +kernel)) (Block.ok.part holds4_13 0 3410 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_11 2211 1786) (Block.part data4_12 0 2850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 2211 1786 (by decide +kernel)) (Block.ok.part holds4_12 0 2850 (by decide +kernel)))
