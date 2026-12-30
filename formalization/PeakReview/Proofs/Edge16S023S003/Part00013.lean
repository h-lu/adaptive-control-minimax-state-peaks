module

public import PeakReview.Proofs.Edge16S023S003.Part00006

/-! Terminal root 16. The kernel checks every transition on 140,931 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.part data3_7 142 3612)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_7 142 3612 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 468 3548) (Block.part data3_7 0 142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 468 3548 (by decide +kernel)) (Block.ok.part holds3_7 0 142 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 982 3034) (Block.part data3_6 0 468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 982 3034 (by decide +kernel)) (Block.ok.part holds3_6 0 468 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 1591 2425) (Block.part data3_5 0 982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1591 2425 (by decide +kernel)) (Block.ok.part holds3_5 0 982 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 2205 1811) (Block.part data3_4 0 1591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2205 1811 (by decide +kernel)) (Block.ok.part holds3_4 0 1591 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 2632 1384) (Block.part data3_3 0 2205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2632 1384 (by decide +kernel)) (Block.ok.part holds3_3 0 2205 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 3019 997) (Block.part data3_2 0 2632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3019 997 (by decide +kernel)) (Block.ok.part holds3_2 0 2632 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3593 423) (Block.part data3_1 0 3019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3593 423 (by decide +kernel)) (Block.ok.part holds3_1 0 3019 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3593)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3593 (by decide +kernel))

theorem holds1_14 : Block.ok 16 data1_14 :=
  Block.pass (b := (Block.add (Block.part data2_15 3552 258) data2_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_15 3552 258 (by decide +kernel)) holds2_16)

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_14 3091 720) (Block.part data2_15 0 3552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_14 3091 720 (by decide +kernel)) (Block.ok.part holds2_15 0 3552 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_13 2554 1256) (Block.part data2_14 0 3091))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 2554 1256 (by decide +kernel)) (Block.ok.part holds2_14 0 3091 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_12 2057 1754) (Block.part data2_13 0 2554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 2057 1754 (by decide +kernel)) (Block.ok.part holds2_13 0 2554 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_11 1497 2313) (Block.part data2_12 0 2057))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 1497 2313 (by decide +kernel)) (Block.ok.part holds2_12 0 2057 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_10 911 2899) (Block.part data2_11 0 1497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 911 2899 (by decide +kernel)) (Block.ok.part holds2_11 0 1497 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_9 308 3503) (Block.part data2_10 0 911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 308 3503 (by decide +kernel)) (Block.ok.part holds2_10 0 911 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 3446 365) (Block.add data2_8 (Block.part data2_9 0 308)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3446 365 (by decide +kernel)) (Block.ok.add holds2_8 (Block.ok.part holds2_9 0 308 (by decide +kernel))))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 2858 952) (Block.part data2_7 0 3446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 2858 952 (by decide +kernel)) (Block.ok.part holds2_7 0 3446 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 2308 1502) (Block.part data2_6 0 2858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2308 1502 (by decide +kernel)) (Block.ok.part holds2_6 0 2858 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 1804 2007) (Block.part data2_5 0 2308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1804 2007 (by decide +kernel)) (Block.ok.part holds2_5 0 2308 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 1329 2481) (Block.part data2_4 0 1804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1329 2481 (by decide +kernel)) (Block.ok.part holds2_4 0 1804 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 830 2981) (Block.part data2_3 0 1329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 830 2981 (by decide +kernel)) (Block.ok.part holds2_3 0 1329 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 362 3448) (Block.part data2_2 0 830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 362 3448 (by decide +kernel)) (Block.ok.part holds2_2 0 830 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 362 (by decide +kernel)))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_13 3445 376) data1_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_13 3445 376 (by decide +kernel)) holds1_14)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_12 3061 760) (Block.part data1_13 0 3445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 3061 760 (by decide +kernel)) (Block.ok.part holds1_13 0 3445 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_11 2562 1259) (Block.part data1_12 0 3061))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 2562 1259 (by decide +kernel)) (Block.ok.part holds1_12 0 3061 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_10 2150 1671) (Block.part data1_11 0 2562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 2150 1671 (by decide +kernel)) (Block.ok.part holds1_11 0 2562 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_9 1469 2352) (Block.part data1_10 0 2150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 1469 2352 (by decide +kernel)) (Block.ok.part holds1_10 0 2150 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_8 707 3114) (Block.part data1_9 0 1469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 707 3114 (by decide +kernel)) (Block.ok.part holds1_9 0 1469 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 3802 19) (Block.add data1_7 (Block.part data1_8 0 707)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 3802 19 (by decide +kernel)) (Block.ok.add holds1_7 (Block.ok.part holds1_8 0 707 (by decide +kernel))))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 3102 719) (Block.part data1_6 0 3802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3102 719 (by decide +kernel)) (Block.ok.part holds1_6 0 3802 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 2494 1327) (Block.part data1_5 0 3102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2494 1327 (by decide +kernel)) (Block.ok.part holds1_5 0 3102 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 2022 1799) (Block.part data1_4 0 2494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2022 1799 (by decide +kernel)) (Block.ok.part holds1_4 0 2494 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 1374 2447) (Block.part data1_3 0 2022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1374 2447 (by decide +kernel)) (Block.ok.part holds1_3 0 2022 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 719 3102) (Block.part data1_2 0 1374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 719 3102 (by decide +kernel)) (Block.ok.part holds1_2 0 1374 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 719 (by decide +kernel)))
