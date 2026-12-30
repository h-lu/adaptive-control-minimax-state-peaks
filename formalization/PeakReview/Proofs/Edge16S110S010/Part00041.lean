module

public import PeakReview.Proofs.Edge16S110S010.Part00034

/-! Terminal root 16. The kernel checks every transition on 163,358 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 3622 401) (Block.add data6_5 (Block.part data6_6 0 309)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3622 401 (by decide +kernel)) (Block.ok.add holds6_5 (Block.ok.part holds6_6 0 309 (by decide +kernel))))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 2760 1263) (Block.part data6_4 0 3622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2760 1263 (by decide +kernel)) (Block.ok.part holds6_4 0 3622 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 1820 2204) (Block.part data6_3 0 2760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1820 2204 (by decide +kernel)) (Block.ok.part holds6_3 0 2760 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 911 3112) (Block.part data6_2 0 1820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 911 3112 (by decide +kernel)) (Block.ok.part holds6_2 0 1820 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 911 (by decide +kernel)))

theorem holds4_23 : Block.ok 16 data4_23 :=
  Block.pass (b := (Block.add (Block.part data5_28 2762 1164) data5_29)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_28 2762 1164 (by decide +kernel)) holds5_29)

theorem holds4_22 : Block.ok 16 data4_22 :=
  Block.pass (b := (Block.add (Block.part data5_27 1700 2226) (Block.part data5_28 0 2762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_27 1700 2226 (by decide +kernel)) (Block.ok.part holds5_28 0 2762 (by decide +kernel)))

theorem holds4_21 : Block.ok 16 data4_21 :=
  Block.pass (b := (Block.add (Block.part data5_26 627 3299) (Block.part data5_27 0 1700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_26 627 3299 (by decide +kernel)) (Block.ok.part holds5_27 0 1700 (by decide +kernel)))

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_24 3376 550) (Block.add data5_25 (Block.part data5_26 0 627)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_24 3376 550 (by decide +kernel)) (Block.ok.add holds5_25 (Block.ok.part holds5_26 0 627 (by decide +kernel))))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_23 2293 1633) (Block.part data5_24 0 3376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_23 2293 1633 (by decide +kernel)) (Block.ok.part holds5_24 0 3376 (by decide +kernel)))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_22 1334 2592) (Block.part data5_23 0 2293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_22 1334 2592 (by decide +kernel)) (Block.ok.part holds5_23 0 2293 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_21 546 3380) (Block.part data5_22 0 1334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 546 3380 (by decide +kernel)) (Block.ok.part holds5_22 0 1334 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_19 3527 400) (Block.add data5_20 (Block.part data5_21 0 546)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 3527 400 (by decide +kernel)) (Block.ok.add holds5_20 (Block.ok.part holds5_21 0 546 (by decide +kernel))))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_18 2790 1136) (Block.part data5_19 0 3527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 2790 1136 (by decide +kernel)) (Block.ok.part holds5_19 0 3527 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_17 1869 2057) (Block.part data5_18 0 2790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 1869 2057 (by decide +kernel)) (Block.ok.part holds5_18 0 2790 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_16 972 2954) (Block.part data5_17 0 1869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 972 2954 (by decide +kernel)) (Block.ok.part holds5_17 0 1869 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_14 3761 165) (Block.add data5_15 (Block.part data5_16 0 972)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 3761 165 (by decide +kernel)) (Block.ok.add holds5_15 (Block.ok.part holds5_16 0 972 (by decide +kernel))))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_13 2814 1112) (Block.part data5_14 0 3761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 2814 1112 (by decide +kernel)) (Block.ok.part holds5_14 0 3761 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_12 1977 1949) (Block.part data5_13 0 2814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 1977 1949 (by decide +kernel)) (Block.ok.part holds5_13 0 2814 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_11 1283 2643) (Block.part data5_12 0 1977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 1283 2643 (by decide +kernel)) (Block.ok.part holds5_12 0 1977 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_10 509 3417) (Block.part data5_11 0 1283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 509 3417 (by decide +kernel)) (Block.ok.part holds5_11 0 1283 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 3643 283) (Block.add data5_9 (Block.part data5_10 0 509)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 3643 283 (by decide +kernel)) (Block.ok.add holds5_9 (Block.ok.part holds5_10 0 509 (by decide +kernel))))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 2768 1158) (Block.part data5_8 0 3643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 2768 1158 (by decide +kernel)) (Block.ok.part holds5_8 0 3643 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_6 1793 2133) (Block.part data5_7 0 2768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1793 2133 (by decide +kernel)) (Block.ok.part holds5_7 0 2768 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_5 895 3031) (Block.part data5_6 0 1793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 895 3031 (by decide +kernel)) (Block.ok.part holds5_6 0 1793 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 3691 235) (Block.add data5_4 (Block.part data5_5 0 895)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3691 235 (by decide +kernel)) (Block.ok.add holds5_4 (Block.ok.part holds5_5 0 895 (by decide +kernel))))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 2545 1381) (Block.part data5_3 0 3691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2545 1381 (by decide +kernel)) (Block.ok.part holds5_3 0 3691 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 1278 2648) (Block.part data5_2 0 2545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1278 2648 (by decide +kernel)) (Block.ok.part holds5_2 0 2545 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 1278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 1278 (by decide +kernel)))

theorem holds3_19 : Block.ok 16 data3_19 :=
  Block.pass (b := (Block.add (Block.part data4_22 3020 866) data4_23)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_22 3020 866 (by decide +kernel)) holds4_23)

theorem holds3_18 : Block.ok 16 data3_18 :=
  Block.pass (b := (Block.add (Block.part data4_21 2211 1675) (Block.part data4_22 0 3020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_21 2211 1675 (by decide +kernel)) (Block.ok.part holds4_22 0 3020 (by decide +kernel)))

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.add (Block.part data4_20 1529 2357) (Block.part data4_21 0 2211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_20 1529 2357 (by decide +kernel)) (Block.ok.part holds4_21 0 2211 (by decide +kernel)))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_19 704 3182) (Block.part data4_20 0 1529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_19 704 3182 (by decide +kernel)) (Block.ok.part holds4_20 0 1529 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_17 3758 128) (Block.add data4_18 (Block.part data4_19 0 704)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 3758 128 (by decide +kernel)) (Block.ok.add holds4_18 (Block.ok.part holds4_19 0 704 (by decide +kernel))))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_16 2966 920) (Block.part data4_17 0 3758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 2966 920 (by decide +kernel)) (Block.ok.part holds4_17 0 3758 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_15 2242 1644) (Block.part data4_16 0 2966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 2242 1644 (by decide +kernel)) (Block.ok.part holds4_16 0 2966 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_14 1444 2442) (Block.part data4_15 0 2242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 1444 2442 (by decide +kernel)) (Block.ok.part holds4_15 0 2242 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_13 763 3123) (Block.part data4_14 0 1444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 763 3123 (by decide +kernel)) (Block.ok.part holds4_14 0 1444 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_12 61 3825) (Block.part data4_13 0 763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 61 3825 (by decide +kernel)) (Block.ok.part holds4_13 0 763 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_10 3235 651) (Block.add data4_11 (Block.part data4_12 0 61)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 3235 651 (by decide +kernel)) (Block.ok.add holds4_11 (Block.ok.part holds4_12 0 61 (by decide +kernel))))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_9 2338 1548) (Block.part data4_10 0 3235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 2338 1548 (by decide +kernel)) (Block.ok.part holds4_10 0 3235 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 1610 2276) (Block.part data4_9 0 2338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 1610 2276 (by decide +kernel)) (Block.ok.part holds4_9 0 2338 (by decide +kernel)))
