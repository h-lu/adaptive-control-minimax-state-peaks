module

public import PeakReview.Proofs.Edge16S101S003.Part00013

/-! Terminal root 16. The kernel checks every transition on 164,330 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_20 2077 1832) (Block.part data6_21 0 2855))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 2077 1832 (by decide +kernel)) (Block.ok.part holds6_21 0 2855 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_19 1410 2498) (Block.part data6_20 0 2077))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 1410 2498 (by decide +kernel)) (Block.ok.part holds6_20 0 2077 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_18 732 3176) (Block.part data6_19 0 1410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 732 3176 (by decide +kernel)) (Block.ok.part holds6_19 0 1410 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_17 125 3784) (Block.part data6_18 0 732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 125 3784 (by decide +kernel)) (Block.ok.part holds6_18 0 732 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_15 3553 356) (Block.add data6_16 (Block.part data6_17 0 125)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 3553 356 (by decide +kernel)) (Block.ok.add holds6_16 (Block.ok.part holds6_17 0 125 (by decide +kernel))))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_14 3047 861) (Block.part data6_15 0 3553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 3047 861 (by decide +kernel)) (Block.ok.part holds6_15 0 3553 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_13 2488 1420) (Block.part data6_14 0 3047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 2488 1420 (by decide +kernel)) (Block.ok.part holds6_14 0 3047 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_12 2224 1685) (Block.part data6_13 0 2488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 2224 1685 (by decide +kernel)) (Block.ok.part holds6_13 0 2488 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_11 1813 2095) (Block.part data6_12 0 2224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 1813 2095 (by decide +kernel)) (Block.ok.part holds6_12 0 2224 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_10 1276 2633) (Block.part data6_11 0 1813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 1276 2633 (by decide +kernel)) (Block.ok.part holds6_11 0 1813 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_9 782 3126) (Block.part data6_10 0 1276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 782 3126 (by decide +kernel)) (Block.ok.part holds6_10 0 1276 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_8 171 3737) (Block.part data6_9 0 782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 171 3737 (by decide +kernel)) (Block.ok.part holds6_9 0 782 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 3415 493) (Block.add data6_7 (Block.part data6_8 0 171)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 3415 493 (by decide +kernel)) (Block.ok.add holds6_7 (Block.ok.part holds6_8 0 171 (by decide +kernel))))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 2792 1117) (Block.part data6_6 0 3415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2792 1117 (by decide +kernel)) (Block.ok.part holds6_6 0 3415 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 2227 1681) (Block.part data6_5 0 2792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2227 1681 (by decide +kernel)) (Block.ok.part holds6_5 0 2792 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 1620 2288) (Block.part data6_4 0 2227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 1620 2288 (by decide +kernel)) (Block.ok.part holds6_4 0 2227 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 1055 2854) (Block.part data6_3 0 1620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1055 2854 (by decide +kernel)) (Block.ok.part holds6_3 0 1620 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 581 3327) (Block.part data6_2 0 1055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 581 3327 (by decide +kernel)) (Block.ok.part holds6_2 0 1055 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 581))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 581 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_18 3294 678) data5_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 3294 678 (by decide +kernel)) holds5_19)

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_17 2669 1303) (Block.part data5_18 0 3294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 2669 1303 (by decide +kernel)) (Block.ok.part holds5_18 0 3294 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_16 2256 1716) (Block.part data5_17 0 2669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 2256 1716 (by decide +kernel)) (Block.ok.part holds5_17 0 2669 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_15 1779 2193) (Block.part data5_16 0 2256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 1779 2193 (by decide +kernel)) (Block.ok.part holds5_16 0 2256 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_14 1259 2713) (Block.part data5_15 0 1779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 1259 2713 (by decide +kernel)) (Block.ok.part holds5_15 0 1779 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_13 721 3251) (Block.part data5_14 0 1259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 721 3251 (by decide +kernel)) (Block.ok.part holds5_14 0 1259 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_12 309 3663) (Block.part data5_13 0 721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 309 3663 (by decide +kernel)) (Block.ok.part holds5_13 0 721 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_10 3917 55) (Block.add data5_11 (Block.part data5_12 0 309)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 3917 55 (by decide +kernel)) (Block.ok.add holds5_11 (Block.ok.part holds5_12 0 309 (by decide +kernel))))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_9 3602 370) (Block.part data5_10 0 3917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 3602 370 (by decide +kernel)) (Block.ok.part holds5_10 0 3917 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_8 3303 669) (Block.part data5_9 0 3602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 3303 669 (by decide +kernel)) (Block.ok.part holds5_9 0 3602 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_7 2948 1024) (Block.part data5_8 0 3303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 2948 1024 (by decide +kernel)) (Block.ok.part holds5_8 0 3303 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_6 2704 1268) (Block.part data5_7 0 2948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 2704 1268 (by decide +kernel)) (Block.ok.part holds5_7 0 2948 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_5 2344 1628) (Block.part data5_6 0 2704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 2344 1628 (by decide +kernel)) (Block.ok.part holds5_6 0 2704 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 1853 2119) (Block.part data5_5 0 2344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 1853 2119 (by decide +kernel)) (Block.ok.part holds5_5 0 2344 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 1352 2620) (Block.part data5_4 0 1853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1352 2620 (by decide +kernel)) (Block.ok.part holds5_4 0 1853 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 917 3055) (Block.part data5_3 0 1352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 917 3055 (by decide +kernel)) (Block.ok.part holds5_3 0 1352 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 402 3570) (Block.part data5_2 0 917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 402 3570 (by decide +kernel)) (Block.ok.part holds5_2 0 917 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 402 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_16 3204 632) data4_17)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 3204 632 (by decide +kernel)) holds4_17)

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_15 2652 1184) (Block.part data4_16 0 3204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 2652 1184 (by decide +kernel)) (Block.ok.part holds4_16 0 3204 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_14 2093 1743) (Block.part data4_15 0 2652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 2093 1743 (by decide +kernel)) (Block.ok.part holds4_15 0 2652 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_13 1408 2428) (Block.part data4_14 0 2093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 1408 2428 (by decide +kernel)) (Block.ok.part holds4_14 0 2093 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_12 720 3116) (Block.part data4_13 0 1408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 720 3116 (by decide +kernel)) (Block.ok.part holds4_13 0 1408 (by decide +kernel)))
