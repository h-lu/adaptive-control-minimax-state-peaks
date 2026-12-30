module

public import PeakReview.Proofs.Edge16S110S009.Part00034

/-! Terminal root 16. The kernel checks every transition on 168,535 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 1245 2692) (Block.part data6_2 0 2399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1245 2692 (by decide +kernel)) (Block.ok.part holds6_2 0 2399 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 1245))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 1245 (by decide +kernel)))

theorem holds4_22 : Block.ok 16 data4_22 :=
  Block.pass (b := (Block.add (Block.part data5_28 2705 1318) data5_29)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_28 2705 1318 (by decide +kernel)) holds5_29)

theorem holds4_21 : Block.ok 16 data4_21 :=
  Block.pass (b := (Block.add (Block.part data5_27 1421 2602) (Block.part data5_28 0 2705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_27 1421 2602 (by decide +kernel)) (Block.ok.part holds5_28 0 2705 (by decide +kernel)))

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_26 218 3805) (Block.part data5_27 0 1421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_26 218 3805 (by decide +kernel)) (Block.ok.part holds5_27 0 1421 (by decide +kernel)))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_24 2927 1096) (Block.add data5_25 (Block.part data5_26 0 218)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_24 2927 1096 (by decide +kernel)) (Block.ok.add holds5_25 (Block.ok.part holds5_26 0 218 (by decide +kernel))))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_23 1570 2453) (Block.part data5_24 0 2927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_23 1570 2453 (by decide +kernel)) (Block.ok.part holds5_24 0 2927 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_22 304 3718) (Block.part data5_23 0 1570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_22 304 3718 (by decide +kernel)) (Block.ok.part holds5_23 0 1570 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_20 3148 875) (Block.add data5_21 (Block.part data5_22 0 304)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 3148 875 (by decide +kernel)) (Block.ok.add holds5_21 (Block.ok.part holds5_22 0 304 (by decide +kernel))))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_19 2009 2014) (Block.part data5_20 0 3148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 2009 2014 (by decide +kernel)) (Block.ok.part holds5_20 0 3148 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_18 849 3174) (Block.part data5_19 0 2009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 849 3174 (by decide +kernel)) (Block.ok.part holds5_19 0 2009 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_16 3788 235) (Block.add data5_17 (Block.part data5_18 0 849)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 3788 235 (by decide +kernel)) (Block.ok.add holds5_17 (Block.ok.part holds5_18 0 849 (by decide +kernel))))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_15 2646 1376) (Block.part data5_16 0 3788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 2646 1376 (by decide +kernel)) (Block.ok.part holds5_16 0 3788 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_14 1327 2696) (Block.part data5_15 0 2646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 1327 2696 (by decide +kernel)) (Block.ok.part holds5_15 0 2646 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_13 32 3991) (Block.part data5_14 0 1327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 32 3991 (by decide +kernel)) (Block.ok.part holds5_14 0 1327 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_11 2956 1067) (Block.add data5_12 (Block.part data5_13 0 32)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 2956 1067 (by decide +kernel)) (Block.ok.add holds5_12 (Block.ok.part holds5_13 0 32 (by decide +kernel))))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_10 1844 2179) (Block.part data5_11 0 2956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 1844 2179 (by decide +kernel)) (Block.ok.part holds5_11 0 2956 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_9 687 3336) (Block.part data5_10 0 1844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 687 3336 (by decide +kernel)) (Block.ok.part holds5_10 0 1844 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 3592 430) (Block.add data5_8 (Block.part data5_9 0 687)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 3592 430 (by decide +kernel)) (Block.ok.add holds5_8 (Block.ok.part holds5_9 0 687 (by decide +kernel))))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_6 2451 1572) (Block.part data5_7 0 3592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 2451 1572 (by decide +kernel)) (Block.ok.part holds5_7 0 3592 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_5 1371 2652) (Block.part data5_6 0 2451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 1371 2652 (by decide +kernel)) (Block.ok.part holds5_6 0 2451 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_4 120 3903) (Block.part data5_5 0 1371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 120 3903 (by decide +kernel)) (Block.ok.part holds5_5 0 1371 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 2881 1142) (Block.add data5_3 (Block.part data5_4 0 120)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2881 1142 (by decide +kernel)) (Block.ok.add holds5_3 (Block.ok.part holds5_4 0 120 (by decide +kernel))))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 1482 2541) (Block.part data5_2 0 2881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1482 2541 (by decide +kernel)) (Block.ok.part holds5_2 0 2881 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 1482))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 1482 (by decide +kernel)))

theorem holds3_18 : Block.ok 16 data3_18 :=
  Block.pass (b := (Block.add (Block.part data4_21 3127 878) data4_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_21 3127 878 (by decide +kernel)) holds4_22)

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.add (Block.part data4_20 2163 1842) (Block.part data4_21 0 3127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_20 2163 1842 (by decide +kernel)) (Block.ok.part holds4_21 0 3127 (by decide +kernel)))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_19 1407 2598) (Block.part data4_20 0 2163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_19 1407 2598 (by decide +kernel)) (Block.ok.part holds4_20 0 2163 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_18 501 3504) (Block.part data4_19 0 1407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 501 3504 (by decide +kernel)) (Block.ok.part holds4_19 0 1407 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_16 3642 363) (Block.add data4_17 (Block.part data4_18 0 501)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 3642 363 (by decide +kernel)) (Block.ok.add holds4_17 (Block.ok.part holds4_18 0 501 (by decide +kernel))))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_15 2750 1255) (Block.part data4_16 0 3642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 2750 1255 (by decide +kernel)) (Block.ok.part holds4_16 0 3642 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_14 1885 2120) (Block.part data4_15 0 2750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 1885 2120 (by decide +kernel)) (Block.ok.part holds4_15 0 2750 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_13 842 3163) (Block.part data4_14 0 1885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 842 3163 (by decide +kernel)) (Block.ok.part holds4_14 0 1885 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_11 3899 106) (Block.add data4_12 (Block.part data4_13 0 842)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 3899 106 (by decide +kernel)) (Block.ok.add holds4_12 (Block.ok.part holds4_13 0 842 (by decide +kernel))))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_10 2998 1007) (Block.part data4_11 0 3899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 2998 1007 (by decide +kernel)) (Block.ok.part holds4_11 0 3899 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_9 2270 1735) (Block.part data4_10 0 2998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 2270 1735 (by decide +kernel)) (Block.ok.part holds4_10 0 2998 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 1528 2477) (Block.part data4_9 0 2270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 1528 2477 (by decide +kernel)) (Block.ok.part holds4_9 0 2270 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_7 886 3119) (Block.part data4_8 0 1528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 886 3119 (by decide +kernel)) (Block.ok.part holds4_8 0 1528 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_6 240 3765) (Block.part data4_7 0 886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 240 3765 (by decide +kernel)) (Block.ok.part holds4_7 0 886 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 3427 578) (Block.add data4_5 (Block.part data4_6 0 240)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3427 578 (by decide +kernel)) (Block.ok.add holds4_5 (Block.ok.part holds4_6 0 240 (by decide +kernel))))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 2487 1518) (Block.part data4_4 0 3427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2487 1518 (by decide +kernel)) (Block.ok.part holds4_4 0 3427 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 1543 2462) (Block.part data4_3 0 2487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1543 2462 (by decide +kernel)) (Block.ok.part holds4_3 0 2487 (by decide +kernel)))
