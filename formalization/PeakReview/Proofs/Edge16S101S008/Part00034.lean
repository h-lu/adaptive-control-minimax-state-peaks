module

public import PeakReview.Proofs.Edge16S101S008.Part00027

/-! Terminal root 16. The kernel checks every transition on 165,799 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_15 2249 1688) (Block.part data8_16 0 2487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 2249 1688 (by decide +kernel)) (Block.ok.part holds8_16 0 2487 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_14 2180 1757) (Block.part data8_15 0 2249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 2180 1757 (by decide +kernel)) (Block.ok.part holds8_15 0 2249 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_13 1969 1968) (Block.part data8_14 0 2180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 1969 1968 (by decide +kernel)) (Block.ok.part holds8_14 0 2180 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_12 1792 2145) (Block.part data8_13 0 1969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 1792 2145 (by decide +kernel)) (Block.ok.part holds8_13 0 1969 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_11 1641 2296) (Block.part data8_12 0 1792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 1641 2296 (by decide +kernel)) (Block.ok.part holds8_12 0 1792 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_10 1404 2533) (Block.part data8_11 0 1641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 1404 2533 (by decide +kernel)) (Block.ok.part holds8_11 0 1641 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_9 1067 2870) (Block.part data8_10 0 1404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 1067 2870 (by decide +kernel)) (Block.ok.part holds8_10 0 1404 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_8 757 3180) (Block.part data8_9 0 1067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 757 3180 (by decide +kernel)) (Block.ok.part holds8_9 0 1067 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_7 610 3327) (Block.part data8_8 0 757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 610 3327 (by decide +kernel)) (Block.ok.part holds8_8 0 757 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_6 565 3372) (Block.part data8_7 0 610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 565 3372 (by decide +kernel)) (Block.ok.part holds8_7 0 610 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_5 529 3408) (Block.part data8_6 0 565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 529 3408 (by decide +kernel)) (Block.ok.part holds8_6 0 565 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_4 468 3469) (Block.part data8_5 0 529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 468 3469 (by decide +kernel)) (Block.ok.part holds8_5 0 529 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_3 333 3604) (Block.part data8_4 0 468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 333 3604 (by decide +kernel)) (Block.ok.part holds8_4 0 468 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 185 3752) (Block.part data8_3 0 333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 185 3752 (by decide +kernel)) (Block.ok.part holds8_3 0 333 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 31 3906) (Block.part data8_2 0 185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 31 3906 (by decide +kernel)) (Block.ok.part holds8_2 0 185 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 31))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 31 (by decide +kernel)))

theorem holds6_30 : Block.ok 16 data6_30 :=
  Block.pass (b := (Block.add (Block.part data7_34 3243 727) data7_35)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_34 3243 727 (by decide +kernel)) holds7_35)

theorem holds6_29 : Block.ok 16 data6_29 :=
  Block.pass (b := (Block.add (Block.part data7_33 2449 1521) (Block.part data7_34 0 3243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_33 2449 1521 (by decide +kernel)) (Block.ok.part holds7_34 0 3243 (by decide +kernel)))

theorem holds6_28 : Block.ok 16 data6_28 :=
  Block.pass (b := (Block.add (Block.part data7_32 1641 2328) (Block.part data7_33 0 2449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_32 1641 2328 (by decide +kernel)) (Block.ok.part holds7_33 0 2449 (by decide +kernel)))

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.add (Block.part data7_31 901 3069) (Block.part data7_32 0 1641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_31 901 3069 (by decide +kernel)) (Block.ok.part holds7_32 0 1641 (by decide +kernel)))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_29 3920 50) (Block.add data7_30 (Block.part data7_31 0 901)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_29 3920 50 (by decide +kernel)) (Block.ok.add holds7_30 (Block.ok.part holds7_31 0 901 (by decide +kernel))))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_28 3025 944) (Block.part data7_29 0 3920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_28 3025 944 (by decide +kernel)) (Block.ok.part holds7_29 0 3920 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_27 2203 1767) (Block.part data7_28 0 3025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_27 2203 1767 (by decide +kernel)) (Block.ok.part holds7_28 0 3025 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_26 1652 2318) (Block.part data7_27 0 2203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_26 1652 2318 (by decide +kernel)) (Block.ok.part holds7_27 0 2203 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_25 949 3020) (Block.part data7_26 0 1652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 949 3020 (by decide +kernel)) (Block.ok.part holds7_26 0 1652 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_24 375 3595) (Block.part data7_25 0 949))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 375 3595 (by decide +kernel)) (Block.ok.part holds7_25 0 949 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_22 3936 34) (Block.add data7_23 (Block.part data7_24 0 375)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 3936 34 (by decide +kernel)) (Block.ok.add holds7_23 (Block.ok.part holds7_24 0 375 (by decide +kernel))))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_21 3466 503) (Block.part data7_22 0 3936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 3466 503 (by decide +kernel)) (Block.ok.part holds7_22 0 3936 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_20 2816 1154) (Block.part data7_21 0 3466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 2816 1154 (by decide +kernel)) (Block.ok.part holds7_21 0 3466 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_19 2215 1755) (Block.part data7_20 0 2816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 2215 1755 (by decide +kernel)) (Block.ok.part holds7_20 0 2816 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_18 1574 2395) (Block.part data7_19 0 2215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 1574 2395 (by decide +kernel)) (Block.ok.part holds7_19 0 2215 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_17 939 3031) (Block.part data7_18 0 1574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 939 3031 (by decide +kernel)) (Block.ok.part holds7_18 0 1574 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_16 195 3775) (Block.part data7_17 0 939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 195 3775 (by decide +kernel)) (Block.ok.part holds7_17 0 939 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_14 3578 391) (Block.add data7_15 (Block.part data7_16 0 195)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 3578 391 (by decide +kernel)) (Block.ok.add holds7_15 (Block.ok.part holds7_16 0 195 (by decide +kernel))))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_13 2972 998) (Block.part data7_14 0 3578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 2972 998 (by decide +kernel)) (Block.ok.part holds7_14 0 3578 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_12 2326 1644) (Block.part data7_13 0 2972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 2326 1644 (by decide +kernel)) (Block.ok.part holds7_13 0 2972 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_11 1829 2141) (Block.part data7_12 0 2326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 1829 2141 (by decide +kernel)) (Block.ok.part holds7_12 0 2326 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_10 1179 2790) (Block.part data7_11 0 1829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 1179 2790 (by decide +kernel)) (Block.ok.part holds7_11 0 1829 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_9 445 3525) (Block.part data7_10 0 1179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 445 3525 (by decide +kernel)) (Block.ok.part holds7_10 0 1179 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_7 3832 137) (Block.add data7_8 (Block.part data7_9 0 445)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3832 137 (by decide +kernel)) (Block.ok.add holds7_8 (Block.ok.part holds7_9 0 445 (by decide +kernel))))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_6 3164 806) (Block.part data7_7 0 3832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 3164 806 (by decide +kernel)) (Block.ok.part holds7_7 0 3832 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_5 2668 1302) (Block.part data7_6 0 3164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2668 1302 (by decide +kernel)) (Block.ok.part holds7_6 0 3164 (by decide +kernel)))
