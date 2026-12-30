module

public import PeakReview.Proofs.Edge16S096S003.Part00006

/-! Terminal root 16. The kernel checks every transition on 163,016 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_13 652 3373) (Block.part data4_14 0 311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 652 3373 (by decide +kernel)) (Block.ok.part holds4_14 0 311 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_12 1219 2805) (Block.part data4_13 0 652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 1219 2805 (by decide +kernel)) (Block.ok.part holds4_13 0 652 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_11 1718 2307) (Block.part data4_12 0 1219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 1718 2307 (by decide +kernel)) (Block.ok.part holds4_12 0 1219 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_10 2178 1846) (Block.part data4_11 0 1718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 2178 1846 (by decide +kernel)) (Block.ok.part holds4_11 0 1718 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_9 2815 1210) (Block.part data4_10 0 2178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 2815 1210 (by decide +kernel)) (Block.ok.part holds4_10 0 2178 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_8 3266 758) (Block.part data4_9 0 2815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 3266 758 (by decide +kernel)) (Block.ok.part holds4_9 0 2815 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_7 3843 182) (Block.part data4_8 0 3266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 3843 182 (by decide +kernel)) (Block.ok.part holds4_8 0 3266 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.part data4_7 610 3233)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_7 610 3233 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_6 1189 2835) (Block.part data4_7 0 610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1189 2835 (by decide +kernel)) (Block.ok.part holds4_7 0 610 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 1827 2198) (Block.part data4_6 0 1189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 1827 2198 (by decide +kernel)) (Block.ok.part holds4_6 0 1189 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 2357 1667) (Block.part data4_5 0 1827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2357 1667 (by decide +kernel)) (Block.ok.part holds4_5 0 1827 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 2652 1373) (Block.part data4_4 0 2357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2652 1373 (by decide +kernel)) (Block.ok.part holds4_4 0 2357 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 3009 1015) (Block.part data4_3 0 2652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3009 1015 (by decide +kernel)) (Block.ok.part holds4_3 0 2652 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 3452 573) (Block.part data4_2 0 3009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3452 573 (by decide +kernel)) (Block.ok.part holds4_2 0 3009 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3755 269) (Block.part data4_1 0 3452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3755 269 (by decide +kernel)) (Block.ok.part holds4_1 0 3452 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3755)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3755 (by decide +kernel))

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.add (Block.part data3_15 3529 359) data3_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_15 3529 359 (by decide +kernel)) holds3_16)

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_14 3223 665) (Block.part data3_15 0 3529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 3223 665 (by decide +kernel)) (Block.ok.part holds3_15 0 3529 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_13 3011 876) (Block.part data3_14 0 3223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 3011 876 (by decide +kernel)) (Block.ok.part holds3_14 0 3223 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_12 2632 1256) (Block.part data3_13 0 3011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 2632 1256 (by decide +kernel)) (Block.ok.part holds3_13 0 3011 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_11 2506 1382) (Block.part data3_12 0 2632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 2506 1382 (by decide +kernel)) (Block.ok.part holds3_12 0 2632 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_10 2280 1607) (Block.part data3_11 0 2506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 2280 1607 (by decide +kernel)) (Block.ok.part holds3_11 0 2506 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_9 1805 2083) (Block.part data3_10 0 2280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 1805 2083 (by decide +kernel)) (Block.ok.part holds3_10 0 2280 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 1653 2235) (Block.part data3_9 0 1805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 1653 2235 (by decide +kernel)) (Block.ok.part holds3_9 0 1805 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 1574 2314) (Block.part data3_8 0 1653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 1574 2314 (by decide +kernel)) (Block.ok.part holds3_8 0 1653 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 1707 2180) (Block.part data3_7 0 1574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 1707 2180 (by decide +kernel)) (Block.ok.part holds3_7 0 1574 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 1717 2171) (Block.part data3_6 0 1707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1717 2171 (by decide +kernel)) (Block.ok.part holds3_6 0 1707 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 1604 2284) (Block.part data3_5 0 1717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1604 2284 (by decide +kernel)) (Block.ok.part holds3_5 0 1717 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 1267 2620) (Block.part data3_4 0 1604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1267 2620 (by decide +kernel)) (Block.ok.part holds3_4 0 1604 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 860 3028) (Block.part data3_3 0 1267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 860 3028 (by decide +kernel)) (Block.ok.part holds3_3 0 1267 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 457 3431) (Block.part data3_2 0 860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 457 3431 (by decide +kernel)) (Block.ok.part holds3_2 0 860 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 457 (by decide +kernel)))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_14 3333 592) data2_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_14 3333 592 (by decide +kernel)) holds2_15)

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_13 2648 1277) (Block.part data2_14 0 3333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 2648 1277 (by decide +kernel)) (Block.ok.part holds2_14 0 3333 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_12 1965 1960) (Block.part data2_13 0 2648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 1965 1960 (by decide +kernel)) (Block.ok.part holds2_13 0 2648 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_11 1385 2540) (Block.part data2_12 0 1965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 1385 2540 (by decide +kernel)) (Block.ok.part holds2_12 0 1965 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_10 675 3251) (Block.part data2_11 0 1385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 675 3251 (by decide +kernel)) (Block.ok.part holds2_11 0 1385 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_9 25 3900) (Block.part data2_10 0 675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 25 3900 (by decide +kernel)) (Block.ok.part holds2_10 0 675 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 3363 562) (Block.add data2_8 (Block.part data2_9 0 25)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3363 562 (by decide +kernel)) (Block.ok.add holds2_8 (Block.ok.part holds2_9 0 25 (by decide +kernel))))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 2801 1124) (Block.part data2_7 0 3363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 2801 1124 (by decide +kernel)) (Block.ok.part holds2_7 0 3363 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 2376 1550) (Block.part data2_6 0 2801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2376 1550 (by decide +kernel)) (Block.ok.part holds2_6 0 2801 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 2086 1839) (Block.part data2_5 0 2376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2086 1839 (by decide +kernel)) (Block.ok.part holds2_5 0 2376 (by decide +kernel)))
