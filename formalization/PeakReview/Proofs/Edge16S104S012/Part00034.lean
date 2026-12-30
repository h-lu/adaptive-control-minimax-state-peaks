module

public import PeakReview.Proofs.Edge16S104S012.Part00027

/-! Terminal root 16. The kernel checks every transition on 164,783 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_8 3183 800) (Block.add data6_9 (Block.part data6_10 0 99)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 3183 800 (by decide +kernel)) (Block.ok.add holds6_9 (Block.ok.part holds6_10 0 99 (by decide +kernel))))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_7 2061 1923) (Block.part data6_8 0 3183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 2061 1923 (by decide +kernel)) (Block.ok.part holds6_8 0 3183 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_6 1065 2918) (Block.part data6_7 0 2061))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 1065 2918 (by decide +kernel)) (Block.ok.part holds6_7 0 2061 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_5 60 3924) (Block.part data6_6 0 1065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 60 3924 (by decide +kernel)) (Block.ok.part holds6_6 0 1065 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 3029 954) (Block.add data6_4 (Block.part data6_5 0 60)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 3029 954 (by decide +kernel)) (Block.ok.add holds6_4 (Block.ok.part holds6_5 0 60 (by decide +kernel))))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 2070 1914) (Block.part data6_3 0 3029))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2070 1914 (by decide +kernel)) (Block.ok.part holds6_3 0 3029 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 1047 2936) (Block.part data6_2 0 2070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1047 2936 (by decide +kernel)) (Block.ok.part holds6_2 0 2070 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 1047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 1047 (by decide +kernel)))

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_23 3305 722) data5_24)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_23 3305 722 (by decide +kernel)) holds5_24)

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_22 2654 1373) (Block.part data5_23 0 3305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_22 2654 1373 (by decide +kernel)) (Block.ok.part holds5_23 0 3305 (by decide +kernel)))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_21 1802 2225) (Block.part data5_22 0 2654))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 1802 2225 (by decide +kernel)) (Block.ok.part holds5_22 0 2654 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_20 773 3254) (Block.part data5_21 0 1802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 773 3254 (by decide +kernel)) (Block.ok.part holds5_21 0 1802 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_19 23 4004) (Block.part data5_20 0 773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 23 4004 (by decide +kernel)) (Block.ok.part holds5_20 0 773 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_17 3459 568) (Block.add data5_18 (Block.part data5_19 0 23)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 3459 568 (by decide +kernel)) (Block.ok.add holds5_18 (Block.ok.part holds5_19 0 23 (by decide +kernel))))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_16 2870 1157) (Block.part data5_17 0 3459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 2870 1157 (by decide +kernel)) (Block.ok.part holds5_17 0 3459 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_15 2323 1704) (Block.part data5_16 0 2870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 2323 1704 (by decide +kernel)) (Block.ok.part holds5_16 0 2870 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_14 1729 2298) (Block.part data5_15 0 2323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 1729 2298 (by decide +kernel)) (Block.ok.part holds5_15 0 2323 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_13 1073 2954) (Block.part data5_14 0 1729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 1073 2954 (by decide +kernel)) (Block.ok.part holds5_14 0 1729 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_12 426 3602) (Block.part data5_13 0 1073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 426 3602 (by decide +kernel)) (Block.ok.part holds5_13 0 1073 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_10 3691 336) (Block.add data5_11 (Block.part data5_12 0 426)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 3691 336 (by decide +kernel)) (Block.ok.add holds5_11 (Block.ok.part holds5_12 0 426 (by decide +kernel))))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 3120 907) (Block.part data5_10 0 3691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 3120 907 (by decide +kernel)) (Block.ok.part holds5_10 0 3691 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 2174 1853) (Block.part data5_9 0 3120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 2174 1853 (by decide +kernel)) (Block.ok.part holds5_9 0 3120 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 1183 2844) (Block.part data5_8 0 2174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 1183 2844 (by decide +kernel)) (Block.ok.part holds5_8 0 2174 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_6 262 3765) (Block.part data5_7 0 1183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 262 3765 (by decide +kernel)) (Block.ok.part holds5_7 0 1183 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 3455 572) (Block.add data5_5 (Block.part data5_6 0 262)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3455 572 (by decide +kernel)) (Block.ok.add holds5_5 (Block.ok.part holds5_6 0 262 (by decide +kernel))))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 2569 1458) (Block.part data5_4 0 3455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2569 1458 (by decide +kernel)) (Block.ok.part holds5_4 0 3455 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 1796 2231) (Block.part data5_3 0 2569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1796 2231 (by decide +kernel)) (Block.ok.part holds5_3 0 2569 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 947 3080) (Block.part data5_2 0 1796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 947 3080 (by decide +kernel)) (Block.ok.part holds5_2 0 1796 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 947 (by decide +kernel)))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_19 2882 1010) data4_20)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_19 2882 1010 (by decide +kernel)) holds4_20)

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_18 1978 1914) (Block.part data4_19 0 2882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 1978 1914 (by decide +kernel)) (Block.ok.part holds4_19 0 2882 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_17 1092 2801) (Block.part data4_18 0 1978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 1092 2801 (by decide +kernel)) (Block.ok.part holds4_18 0 1978 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_16 219 3673) (Block.part data4_17 0 1092))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 219 3673 (by decide +kernel)) (Block.ok.part holds4_17 0 1092 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_14 3131 762) (Block.add data4_15 (Block.part data4_16 0 219)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 3131 762 (by decide +kernel)) (Block.ok.add holds4_15 (Block.ok.part holds4_16 0 219 (by decide +kernel))))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_13 2192 1700) (Block.part data4_14 0 3131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 2192 1700 (by decide +kernel)) (Block.ok.part holds4_14 0 3131 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_12 1324 2568) (Block.part data4_13 0 2192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 1324 2568 (by decide +kernel)) (Block.ok.part holds4_13 0 2192 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_11 389 3504) (Block.part data4_12 0 1324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 389 3504 (by decide +kernel)) (Block.ok.part holds4_12 0 1324 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_9 3369 523) (Block.add data4_10 (Block.part data4_11 0 389)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 3369 523 (by decide +kernel)) (Block.ok.add holds4_10 (Block.ok.part holds4_11 0 389 (by decide +kernel))))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 2473 1420) (Block.part data4_9 0 3369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2473 1420 (by decide +kernel)) (Block.ok.part holds4_9 0 3369 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_7 1685 2207) (Block.part data4_8 0 2473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 1685 2207 (by decide +kernel)) (Block.ok.part holds4_8 0 2473 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_6 824 3068) (Block.part data4_7 0 1685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 824 3068 (by decide +kernel)) (Block.ok.part holds4_7 0 1685 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_5 41 3852) (Block.part data4_6 0 824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 41 3852 (by decide +kernel)) (Block.ok.part holds4_6 0 824 (by decide +kernel)))
