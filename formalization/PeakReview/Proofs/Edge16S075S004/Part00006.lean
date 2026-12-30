module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S075S004.Data

/-! Terminal root 16. The kernel checks every transition on 164,408 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_0 1163 562)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1163 562 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_0 761 402)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 761 402 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 386 375)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 386 375 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 386)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 386 (by decide +kernel))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.part data4_3 1714 1987)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 1714 1987 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_2 3617 84) (Block.part data4_3 0 1714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3617 84 (by decide +kernel)) (Block.ok.part holds4_3 0 1714 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.part data4_2 1881 1736)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 1881 1736 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_2 280 1601)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 280 1601 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_1 2507 1194) (Block.part data4_2 0 280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2507 1194 (by decide +kernel)) (Block.ok.part holds4_2 0 280 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_1 1121 1386)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1121 1386 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_0 3369 331) (Block.part data4_1 0 1121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3369 331 (by decide +kernel)) (Block.ok.part holds4_1 0 1121 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 1682 1687)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1682 1687 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1682)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1682 (by decide +kernel))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.part data3_8 848 2984)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_8 848 2984 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_7 1820 2011) (Block.part data3_8 0 848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 1820 2011 (by decide +kernel)) (Block.ok.part holds3_8 0 848 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_6 2978 854) (Block.part data3_7 0 1820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2978 854 (by decide +kernel)) (Block.ok.part holds3_7 0 1820 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.part data3_6 252 2726)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_6 252 2726 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_5 1464 2367) (Block.part data3_6 0 252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1464 2367 (by decide +kernel)) (Block.ok.part holds3_6 0 252 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_4 2504 1328) (Block.part data3_5 0 1464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2504 1328 (by decide +kernel)) (Block.ok.part holds3_5 0 1464 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_3 3385 446) (Block.part data3_4 0 2504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3385 446 (by decide +kernel)) (Block.ok.part holds3_4 0 2504 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_3 397 2988)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 397 2988 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 1197 2635) (Block.part data3_3 0 397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1197 2635 (by decide +kernel)) (Block.ok.part holds3_3 0 397 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 2064 1767) (Block.part data3_2 0 1197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2064 1767 (by decide +kernel)) (Block.ok.part holds3_2 0 1197 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2990 841) (Block.part data3_1 0 2064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2990 841 (by decide +kernel)) (Block.ok.part holds3_1 0 2064 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2990)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2990 (by decide +kernel))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.part data2_11 221 3762)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_11 221 3762 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_10 647 3335) (Block.part data2_11 0 221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 647 3335 (by decide +kernel)) (Block.ok.part holds2_11 0 221 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 932 3050) (Block.part data2_10 0 647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 932 3050 (by decide +kernel)) (Block.ok.part holds2_10 0 647 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 1256 2726) (Block.part data2_9 0 932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 1256 2726 (by decide +kernel)) (Block.ok.part holds2_9 0 932 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 1698 2284) (Block.part data2_8 0 1256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1698 2284 (by decide +kernel)) (Block.ok.part holds2_8 0 1256 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 2043 1939) (Block.part data2_7 0 1698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 2043 1939 (by decide +kernel)) (Block.ok.part holds2_7 0 1698 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 2357 1625) (Block.part data2_6 0 2043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2357 1625 (by decide +kernel)) (Block.ok.part holds2_6 0 2043 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 2643 1339) (Block.part data2_5 0 2357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2643 1339 (by decide +kernel)) (Block.ok.part holds2_5 0 2357 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 2903 1079) (Block.part data2_4 0 2643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2903 1079 (by decide +kernel)) (Block.ok.part holds2_4 0 2643 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 3052 930) (Block.part data2_3 0 2903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 3052 930 (by decide +kernel)) (Block.ok.part holds2_3 0 2903 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 3283 699) (Block.part data2_2 0 3052))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3283 699 (by decide +kernel)) (Block.ok.part holds2_2 0 3052 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3618 364) (Block.part data2_1 0 3283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3618 364 (by decide +kernel)) (Block.ok.part holds2_1 0 3283 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3618)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3618 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_11 3207 683) data1_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 3207 683 (by decide +kernel)) holds1_12)

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_10 2777 1113) (Block.part data1_11 0 3207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 2777 1113 (by decide +kernel)) (Block.ok.part holds1_11 0 3207 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 2462 1428) (Block.part data1_10 0 2777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 2462 1428 (by decide +kernel)) (Block.ok.part holds1_10 0 2777 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 2229 1661) (Block.part data1_9 0 2462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 2229 1661 (by decide +kernel)) (Block.ok.part holds1_9 0 2462 (by decide +kernel)))
