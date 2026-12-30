module

public import PeakReview.Proofs.Edge20S003.Part00055

/-! Terminal root 20. The kernel checks every transition on 158,545 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 3723 249) (Block.part data10_1 0 3468))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3723 249 (by decide +kernel)) (Block.ok.part holds10_1 0 3468 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 3723)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 3723 (by decide +kernel))

theorem holds8_14 : Block.ok 20 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_16 3024 814) data9_17)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 3024 814 (by decide +kernel)) holds9_17)

theorem holds8_13 : Block.ok 20 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_15 2256 1581) (Block.part data9_16 0 3024))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 2256 1581 (by decide +kernel)) (Block.ok.part holds9_16 0 3024 (by decide +kernel)))

theorem holds8_12 : Block.ok 20 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_14 1457 2381) (Block.part data9_15 0 2256))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 1457 2381 (by decide +kernel)) (Block.ok.part holds9_15 0 2256 (by decide +kernel)))

theorem holds8_11 : Block.ok 20 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_13 634 3204) (Block.part data9_14 0 1457))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 634 3204 (by decide +kernel)) (Block.ok.part holds9_14 0 1457 (by decide +kernel)))

theorem holds8_10 : Block.ok 20 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_11 3720 118) (Block.add data9_12 (Block.part data9_13 0 634)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 3720 118 (by decide +kernel)) (Block.ok.add holds9_12 (Block.ok.part holds9_13 0 634 (by decide +kernel))))

theorem holds8_9 : Block.ok 20 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_10 2739 1098) (Block.part data9_11 0 3720))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 2739 1098 (by decide +kernel)) (Block.ok.part holds9_11 0 3720 (by decide +kernel)))

theorem holds8_8 : Block.ok 20 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_9 1905 1933) (Block.part data9_10 0 2739))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 1905 1933 (by decide +kernel)) (Block.ok.part holds9_10 0 2739 (by decide +kernel)))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_8 1057 2781) (Block.part data9_9 0 1905))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 1057 2781 (by decide +kernel)) (Block.ok.part holds9_9 0 1905 (by decide +kernel)))

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_7 239 3598) (Block.part data9_8 0 1057))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 239 3598 (by decide +kernel)) (Block.ok.part holds9_8 0 1057 (by decide +kernel)))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_5 3134 703) (Block.add data9_6 (Block.part data9_7 0 239)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 3134 703 (by decide +kernel)) (Block.ok.add holds9_6 (Block.ok.part holds9_7 0 239 (by decide +kernel))))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_4 2214 1624) (Block.part data9_5 0 3134))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2214 1624 (by decide +kernel)) (Block.ok.part holds9_5 0 3134 (by decide +kernel)))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 1497 2341) (Block.part data9_4 0 2214))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1497 2341 (by decide +kernel)) (Block.ok.part holds9_4 0 2214 (by decide +kernel)))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 989 2848) (Block.part data9_3 0 1497))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 989 2848 (by decide +kernel)) (Block.ok.part holds9_3 0 1497 (by decide +kernel)))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 419 3419) (Block.part data9_2 0 989))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 419 3419 (by decide +kernel)) (Block.ok.part holds9_2 0 989 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 419))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 419 (by decide +kernel)))

theorem holds7_10 : Block.ok 20 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_13 2423 1420) data8_14)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 2423 1420 (by decide +kernel)) holds8_14)

theorem holds7_9 : Block.ok 20 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_12 944 2898) (Block.part data8_13 0 2423))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 944 2898 (by decide +kernel)) (Block.ok.part holds8_13 0 2423 (by decide +kernel)))

theorem holds7_8 : Block.ok 20 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_10 3357 485) (Block.add data8_11 (Block.part data8_12 0 944)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 3357 485 (by decide +kernel)) (Block.ok.add holds8_11 (Block.ok.part holds8_12 0 944 (by decide +kernel))))

theorem holds7_7 : Block.ok 20 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_9 1972 1871) (Block.part data8_10 0 3357))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 1972 1871 (by decide +kernel)) (Block.ok.part holds8_10 0 3357 (by decide +kernel)))

theorem holds7_6 : Block.ok 20 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_8 499 3343) (Block.part data8_9 0 1972))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 499 3343 (by decide +kernel)) (Block.ok.part holds8_9 0 1972 (by decide +kernel)))

theorem holds7_5 : Block.ok 20 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_6 2862 980) (Block.add data8_7 (Block.part data8_8 0 499)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2862 980 (by decide +kernel)) (Block.ok.add holds8_7 (Block.ok.part holds8_8 0 499 (by decide +kernel))))

theorem holds7_4 : Block.ok 20 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_5 1330 2513) (Block.part data8_6 0 2862))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 1330 2513 (by decide +kernel)) (Block.ok.part holds8_6 0 2862 (by decide +kernel)))

theorem holds7_3 : Block.ok 20 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_4 18 3824) (Block.part data8_5 0 1330))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 18 3824 (by decide +kernel)) (Block.ok.part holds8_5 0 1330 (by decide +kernel)))

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 2522 1320) (Block.add data8_3 (Block.part data8_4 0 18)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2522 1320 (by decide +kernel)) (Block.ok.add holds8_3 (Block.ok.part holds8_4 0 18 (by decide +kernel))))

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 1243 2600) (Block.part data8_2 0 2522))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1243 2600 (by decide +kernel)) (Block.ok.part holds8_2 0 2522 (by decide +kernel)))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 1243))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 1243 (by decide +kernel)))

theorem holds6_7 : Block.ok 20 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_9 2366 1489) data7_10)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 2366 1489 (by decide +kernel)) holds7_10)

theorem holds6_6 : Block.ok 20 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_8 927 2927) (Block.part data7_9 0 2366))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 927 2927 (by decide +kernel)) (Block.ok.part holds7_9 0 2366 (by decide +kernel)))

theorem holds6_5 : Block.ok 20 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_6 3300 554) (Block.add data7_7 (Block.part data7_8 0 927)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 3300 554 (by decide +kernel)) (Block.ok.add holds7_7 (Block.ok.part holds7_8 0 927 (by decide +kernel))))

theorem holds6_4 : Block.ok 20 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_5 1789 2066) (Block.part data7_6 0 3300))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 1789 2066 (by decide +kernel)) (Block.ok.part holds7_6 0 3300 (by decide +kernel)))

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_4 260 3594) (Block.part data7_5 0 1789))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 260 3594 (by decide +kernel)) (Block.ok.part holds7_5 0 1789 (by decide +kernel)))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 2722 1132) (Block.add data7_3 (Block.part data7_4 0 260)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2722 1132 (by decide +kernel)) (Block.ok.add holds7_3 (Block.ok.part holds7_4 0 260 (by decide +kernel))))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 1323 2532) (Block.part data7_2 0 2722))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1323 2532 (by decide +kernel)) (Block.ok.part holds7_2 0 2722 (by decide +kernel)))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 1323))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 1323 (by decide +kernel)))

theorem holds5_4 : Block.ok 20 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_6 1461 2122) data6_7)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 1461 2122 (by decide +kernel)) holds6_7)

theorem holds5_3 : Block.ok 20 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_4 2922 661) (Block.add data6_5 (Block.part data6_6 0 1461)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2922 661 (by decide +kernel)) (Block.ok.add holds6_5 (Block.ok.part holds6_6 0 1461 (by decide +kernel))))

theorem holds5_2 : Block.ok 20 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_3 750 2833) (Block.part data6_4 0 2922))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 750 2833 (by decide +kernel)) (Block.ok.part holds6_4 0 2922 (by decide +kernel)))

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 2089 1494) (Block.add data6_2 (Block.part data6_3 0 750)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2089 1494 (by decide +kernel)) (Block.ok.add holds6_2 (Block.ok.part holds6_3 0 750 (by decide +kernel))))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 2089))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 2089 (by decide +kernel)))

theorem holds4_3 : Block.ok 20 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 3090 681) data5_4)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3090 681 (by decide +kernel)) holds5_4)
