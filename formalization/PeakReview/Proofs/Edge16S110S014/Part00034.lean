module

public import PeakReview.Proofs.Edge16S110S014.Part00027

/-! Terminal root 16. The kernel checks every transition on 167,029 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_16 900 3063) (Block.part data6_17 0 2194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 900 3063 (by decide +kernel)) (Block.ok.part holds6_17 0 2194 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_14 3521 442) (Block.add data6_15 (Block.part data6_16 0 900)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 3521 442 (by decide +kernel)) (Block.ok.add holds6_15 (Block.ok.part holds6_16 0 900 (by decide +kernel))))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_13 2120 1843) (Block.part data6_14 0 3521))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 2120 1843 (by decide +kernel)) (Block.ok.part holds6_14 0 3521 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_12 699 3264) (Block.part data6_13 0 2120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 699 3264 (by decide +kernel)) (Block.ok.part holds6_13 0 2120 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_10 3260 703) (Block.add data6_11 (Block.part data6_12 0 699)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 3260 703 (by decide +kernel)) (Block.ok.add holds6_11 (Block.ok.part holds6_12 0 699 (by decide +kernel))))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_9 1808 2155) (Block.part data6_10 0 3260))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 1808 2155 (by decide +kernel)) (Block.ok.part holds6_10 0 3260 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_8 335 3628) (Block.part data6_9 0 1808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 335 3628 (by decide +kernel)) (Block.ok.part holds6_9 0 1808 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_6 2902 1061) (Block.add data6_7 (Block.part data6_8 0 335)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2902 1061 (by decide +kernel)) (Block.ok.add holds6_7 (Block.ok.part holds6_8 0 335 (by decide +kernel))))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_5 1506 2457) (Block.part data6_6 0 2902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 1506 2457 (by decide +kernel)) (Block.ok.part holds6_6 0 2902 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_4 158 3805) (Block.part data6_5 0 1506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 158 3805 (by decide +kernel)) (Block.ok.part holds6_5 0 1506 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 2718 1245) (Block.add data6_3 (Block.part data6_4 0 158)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2718 1245 (by decide +kernel)) (Block.ok.add holds6_3 (Block.ok.part holds6_4 0 158 (by decide +kernel))))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 1307 2656) (Block.part data6_2 0 2718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1307 2656 (by decide +kernel)) (Block.ok.part holds6_2 0 2718 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 1307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 1307 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_20 2844 1122) data5_21)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 2844 1122 (by decide +kernel)) holds5_21)

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_19 1818 2148) (Block.part data5_20 0 2844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 1818 2148 (by decide +kernel)) (Block.ok.part holds5_20 0 2844 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_18 760 3207) (Block.part data5_19 0 1818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 760 3207 (by decide +kernel)) (Block.ok.part holds5_19 0 1818 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_16 3477 489) (Block.add data5_17 (Block.part data5_18 0 760)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 3477 489 (by decide +kernel)) (Block.ok.add holds5_17 (Block.ok.part holds5_18 0 760 (by decide +kernel))))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_15 2068 1899) (Block.part data5_16 0 3477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 2068 1899 (by decide +kernel)) (Block.ok.part holds5_16 0 3477 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_14 790 3176) (Block.part data5_15 0 2068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 790 3176 (by decide +kernel)) (Block.ok.part holds5_15 0 2068 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_12 3568 399) (Block.add data5_13 (Block.part data5_14 0 790)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 3568 399 (by decide +kernel)) (Block.ok.add holds5_13 (Block.ok.part holds5_14 0 790 (by decide +kernel))))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_11 2359 1607) (Block.part data5_12 0 3568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 2359 1607 (by decide +kernel)) (Block.ok.part holds5_12 0 3568 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_10 1334 2632) (Block.part data5_11 0 2359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 1334 2632 (by decide +kernel)) (Block.ok.part holds5_11 0 2359 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_9 16 3951) (Block.part data5_10 0 1334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 16 3951 (by decide +kernel)) (Block.ok.part holds5_10 0 1334 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 2674 1292) (Block.add data5_8 (Block.part data5_9 0 16)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 2674 1292 (by decide +kernel)) (Block.ok.add holds5_8 (Block.ok.part holds5_9 0 16 (by decide +kernel))))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_6 1523 2444) (Block.part data5_7 0 2674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1523 2444 (by decide +kernel)) (Block.ok.part holds5_7 0 2674 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_5 557 3409) (Block.part data5_6 0 1523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 557 3409 (by decide +kernel)) (Block.ok.part holds5_6 0 1523 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 3508 459) (Block.add data5_4 (Block.part data5_5 0 557)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3508 459 (by decide +kernel)) (Block.ok.add holds5_4 (Block.ok.part holds5_5 0 557 (by decide +kernel))))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 2335 1631) (Block.part data5_3 0 3508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2335 1631 (by decide +kernel)) (Block.ok.part holds5_3 0 3508 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 1152 2814) (Block.part data5_2 0 2335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1152 2814 (by decide +kernel)) (Block.ok.part holds5_2 0 2335 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 1152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 1152 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_15 3201 825) data4_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 3201 825 (by decide +kernel)) holds4_16)

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_14 2390 1637) (Block.part data4_15 0 3201))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 2390 1637 (by decide +kernel)) (Block.ok.part holds4_15 0 3201 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_13 1585 2441) (Block.part data4_14 0 2390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 1585 2441 (by decide +kernel)) (Block.ok.part holds4_14 0 2390 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_12 924 3103) (Block.part data4_13 0 1585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 924 3103 (by decide +kernel)) (Block.ok.part holds4_13 0 1585 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_11 126 3900) (Block.part data4_12 0 924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 126 3900 (by decide +kernel)) (Block.ok.part holds4_12 0 924 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_9 3377 650) (Block.add data4_10 (Block.part data4_11 0 126)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 3377 650 (by decide +kernel)) (Block.ok.add holds4_10 (Block.ok.part holds4_11 0 126 (by decide +kernel))))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 2544 1482) (Block.part data4_9 0 3377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2544 1482 (by decide +kernel)) (Block.ok.part holds4_9 0 3377 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_7 1683 2344) (Block.part data4_8 0 2544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 1683 2344 (by decide +kernel)) (Block.ok.part holds4_8 0 2544 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_6 740 3286) (Block.part data4_7 0 1683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 740 3286 (by decide +kernel)) (Block.ok.part holds4_7 0 1683 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 3777 250) (Block.add data4_5 (Block.part data4_6 0 740)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3777 250 (by decide +kernel)) (Block.ok.add holds4_5 (Block.ok.part holds4_6 0 740 (by decide +kernel))))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 2804 1222) (Block.part data4_4 0 3777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2804 1222 (by decide +kernel)) (Block.ok.part holds4_4 0 3777 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 1786 2241) (Block.part data4_3 0 2804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1786 2241 (by decide +kernel)) (Block.ok.part holds4_3 0 2804 (by decide +kernel)))
