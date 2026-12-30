module

public import PeakReview.Proofs.Edge16S110S003.Part00006

/-! Terminal root 16. The kernel checks every transition on 159,645 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_8 2288 1680) (Block.part data6_9 0 1826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 2288 1680 (by decide +kernel)) (Block.ok.part holds6_9 0 1826 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_7 2695 1272) (Block.part data6_8 0 2288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 2695 1272 (by decide +kernel)) (Block.ok.part holds6_8 0 2288 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_6 3084 884) (Block.part data6_7 0 2695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 3084 884 (by decide +kernel)) (Block.ok.part holds6_7 0 2695 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_5 3562 406) (Block.part data6_6 0 3084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 3562 406 (by decide +kernel)) (Block.ok.part holds6_6 0 3084 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.part data6_5 200 3362)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 200 3362 (by decide +kernel))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_4 853 3114) (Block.part data6_5 0 200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 853 3114 (by decide +kernel)) (Block.ok.part holds6_5 0 200 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_3 1625 2343) (Block.part data6_4 0 853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 1625 2343 (by decide +kernel)) (Block.ok.part holds6_4 0 853 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_2 2352 1615) (Block.part data6_3 0 1625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2352 1615 (by decide +kernel)) (Block.ok.part holds6_3 0 1625 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 2957 1011) (Block.part data6_2 0 2352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2957 1011 (by decide +kernel)) (Block.ok.part holds6_2 0 2352 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 3399 568) (Block.part data6_1 0 2957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 3399 568 (by decide +kernel)) (Block.ok.part holds6_1 0 2957 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 3399)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 3399 (by decide +kernel))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_14 3249 537) data5_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 3249 537 (by decide +kernel)) holds5_15)

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_13 2890 896) (Block.part data5_14 0 3249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 2890 896 (by decide +kernel)) (Block.ok.part holds5_14 0 3249 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_12 2538 1248) (Block.part data5_13 0 2890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 2538 1248 (by decide +kernel)) (Block.ok.part holds5_13 0 2890 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_11 2443 1343) (Block.part data5_12 0 2538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 2443 1343 (by decide +kernel)) (Block.ok.part holds5_12 0 2538 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_10 2187 1598) (Block.part data5_11 0 2443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 2187 1598 (by decide +kernel)) (Block.ok.part holds5_11 0 2443 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_9 1831 1955) (Block.part data5_10 0 2187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 1831 1955 (by decide +kernel)) (Block.ok.part holds5_10 0 2187 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_8 1475 2311) (Block.part data5_9 0 1831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 1475 2311 (by decide +kernel)) (Block.ok.part holds5_9 0 1831 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_7 1302 2484) (Block.part data5_8 0 1475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 1302 2484 (by decide +kernel)) (Block.ok.part holds5_8 0 1475 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_6 1127 2659) (Block.part data5_7 0 1302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1127 2659 (by decide +kernel)) (Block.ok.part holds5_7 0 1302 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_5 901 2884) (Block.part data5_6 0 1127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 901 2884 (by decide +kernel)) (Block.ok.part holds5_6 0 1127 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 799 2987) (Block.part data5_5 0 901))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 799 2987 (by decide +kernel)) (Block.ok.part holds5_5 0 901 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 669 3117) (Block.part data5_4 0 799))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 669 3117 (by decide +kernel)) (Block.ok.part holds5_4 0 799 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 292 3494) (Block.part data5_3 0 669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 292 3494 (by decide +kernel)) (Block.ok.part holds5_3 0 669 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 141 3645) (Block.part data5_2 0 292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 141 3645 (by decide +kernel)) (Block.ok.part holds5_2 0 292 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 141 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_13 3436 369) data4_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 3436 369 (by decide +kernel)) holds4_14)

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_12 3069 736) (Block.part data4_13 0 3436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 3069 736 (by decide +kernel)) (Block.ok.part holds4_13 0 3436 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_11 2704 1101) (Block.part data4_12 0 3069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 2704 1101 (by decide +kernel)) (Block.ok.part holds4_12 0 3069 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_10 2297 1507) (Block.part data4_11 0 2704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 2297 1507 (by decide +kernel)) (Block.ok.part holds4_11 0 2704 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_9 2005 1800) (Block.part data4_10 0 2297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 2005 1800 (by decide +kernel)) (Block.ok.part holds4_10 0 2297 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_8 1774 2031) (Block.part data4_9 0 2005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 1774 2031 (by decide +kernel)) (Block.ok.part holds4_9 0 2005 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_7 1514 2291) (Block.part data4_8 0 1774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 1514 2291 (by decide +kernel)) (Block.ok.part holds4_8 0 1774 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_6 1489 2316) (Block.part data4_7 0 1514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1489 2316 (by decide +kernel)) (Block.ok.part holds4_7 0 1514 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_5 1259 2545) (Block.part data4_6 0 1489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 1259 2545 (by decide +kernel)) (Block.ok.part holds4_6 0 1489 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 923 2882) (Block.part data4_5 0 1259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 923 2882 (by decide +kernel)) (Block.ok.part holds4_5 0 1259 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 669 3136) (Block.part data4_4 0 923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 669 3136 (by decide +kernel)) (Block.ok.part holds4_4 0 923 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 475 3330) (Block.part data4_3 0 669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 475 3330 (by decide +kernel)) (Block.ok.part holds4_3 0 669 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 282 3523) (Block.part data4_2 0 475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 282 3523 (by decide +kernel)) (Block.ok.part holds4_2 0 475 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 282 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_12 3347 447) data3_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 3347 447 (by decide +kernel)) holds3_13)

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_11 3066 727) (Block.part data3_12 0 3347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 3066 727 (by decide +kernel)) (Block.ok.part holds3_12 0 3347 (by decide +kernel)))
