module

public import PeakReview.Proofs.Edge20S014S005.Part00013

/-! Terminal root 20. The kernel checks every transition on 119,267 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds2_7 : Block.ok 20 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 3408 433) (Block.part data3_7 0 3650))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 3408 433 (by decide +kernel)) (Block.ok.part holds3_7 0 3650 (by decide +kernel)))

theorem holds2_6 : Block.ok 20 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 3272 569) (Block.part data3_6 0 3408))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3272 569 (by decide +kernel)) (Block.ok.part holds3_6 0 3408 (by decide +kernel)))

theorem holds2_5 : Block.ok 20 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 3280 562) (Block.part data3_5 0 3272))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3280 562 (by decide +kernel)) (Block.ok.part holds3_5 0 3272 (by decide +kernel)))

theorem holds2_4 : Block.ok 20 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 3336 505) (Block.part data3_4 0 3280))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3336 505 (by decide +kernel)) (Block.ok.part holds3_4 0 3280 (by decide +kernel)))

theorem holds2_3 : Block.ok 20 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 3319 523) (Block.part data3_3 0 3336))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 3319 523 (by decide +kernel)) (Block.ok.part holds3_3 0 3336 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 3499 342) (Block.part data3_2 0 3319))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3499 342 (by decide +kernel)) (Block.ok.part holds3_2 0 3319 (by decide +kernel)))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3621 220) (Block.part data3_1 0 3499))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3621 220 (by decide +kernel)) (Block.ok.part holds3_1 0 3499 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3621)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3621 (by decide +kernel))

theorem holds1_10 : Block.ok 20 data1_10 :=
  Block.pass (b := (Block.part data2_9 350 3502)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_9 350 3502 (by decide +kernel))

theorem holds1_9 : Block.ok 20 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 658 3194) (Block.part data2_9 0 350))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 658 3194 (by decide +kernel)) (Block.ok.part holds2_9 0 350 (by decide +kernel)))

theorem holds1_8 : Block.ok 20 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 988 2863) (Block.part data2_8 0 658))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 988 2863 (by decide +kernel)) (Block.ok.part holds2_8 0 658 (by decide +kernel)))

theorem holds1_7 : Block.ok 20 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 1161 2691) (Block.part data2_7 0 988))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1161 2691 (by decide +kernel)) (Block.ok.part holds2_7 0 988 (by decide +kernel)))

theorem holds1_6 : Block.ok 20 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 1283 2568) (Block.part data2_6 0 1161))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1283 2568 (by decide +kernel)) (Block.ok.part holds2_6 0 1161 (by decide +kernel)))

theorem holds1_5 : Block.ok 20 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 1541 2311) (Block.part data2_5 0 1283))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1541 2311 (by decide +kernel)) (Block.ok.part holds2_5 0 1283 (by decide +kernel)))

theorem holds1_4 : Block.ok 20 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 1824 2028) (Block.part data2_4 0 1541))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1824 2028 (by decide +kernel)) (Block.ok.part holds2_4 0 1541 (by decide +kernel)))

theorem holds1_3 : Block.ok 20 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 2151 1700) (Block.part data2_3 0 1824))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2151 1700 (by decide +kernel)) (Block.ok.part holds2_3 0 1824 (by decide +kernel)))

theorem holds1_2 : Block.ok 20 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2565 1287) (Block.part data2_2 0 2151))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2565 1287 (by decide +kernel)) (Block.ok.part holds2_2 0 2151 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3292 559) (Block.part data2_1 0 2565))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3292 559 (by decide +kernel)) (Block.ok.part holds2_1 0 2565 (by decide +kernel)))

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3292)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3292 (by decide +kernel))

theorem holds0_11 : Block.ok 20 data0_11 :=
  Block.pass (b := (Block.part data1_10 711 2967)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_10 711 2967 (by decide +kernel))

theorem holds0_10 : Block.ok 20 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 1210 2468) (Block.part data1_10 0 711))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 1210 2468 (by decide +kernel)) (Block.ok.part holds1_10 0 711 (by decide +kernel)))

theorem holds0_9 : Block.ok 20 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 1636 2042) (Block.part data1_9 0 1210))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 1636 2042 (by decide +kernel)) (Block.ok.part holds1_9 0 1210 (by decide +kernel)))

theorem holds0_8 : Block.ok 20 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 1828 1850) (Block.part data1_8 0 1636))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1828 1850 (by decide +kernel)) (Block.ok.part holds1_8 0 1636 (by decide +kernel)))

theorem holds0_7 : Block.ok 20 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 1838 1840) (Block.part data1_7 0 1828))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1838 1840 (by decide +kernel)) (Block.ok.part holds1_7 0 1828 (by decide +kernel)))

theorem holds0_6 : Block.ok 20 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 1947 1730) (Block.part data1_6 0 1838))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1947 1730 (by decide +kernel)) (Block.ok.part holds1_6 0 1838 (by decide +kernel)))

theorem holds0_5 : Block.ok 20 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 2218 1460) (Block.part data1_5 0 1947))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2218 1460 (by decide +kernel)) (Block.ok.part holds1_5 0 1947 (by decide +kernel)))

theorem holds0_4 : Block.ok 20 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 2465 1213) (Block.part data1_4 0 2218))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2465 1213 (by decide +kernel)) (Block.ok.part holds1_4 0 2218 (by decide +kernel)))

theorem holds0_3 : Block.ok 20 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 2650 1028) (Block.part data1_3 0 2465))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 2650 1028 (by decide +kernel)) (Block.ok.part holds1_3 0 2465 (by decide +kernel)))

theorem holds0_2 : Block.ok 20 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3004 674) (Block.part data1_2 0 2650))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3004 674 (by decide +kernel)) (Block.ok.part holds1_2 0 2650 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3320 357) (Block.part data1_1 0 3004))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3320 357 (by decide +kernel)) (Block.ok.part holds1_1 0 3004 (by decide +kernel)))

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3320)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3320 (by decide +kernel))
