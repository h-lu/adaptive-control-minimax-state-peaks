module

public import PeakReview.Proofs.Edge16S084S006.Part00013

/-! Terminal root 16. The kernel checks every transition on 163,392 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_10 1526 2470) (Block.part data4_11 0 2211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 1526 2470 (by decide +kernel)) (Block.ok.part holds4_11 0 2211 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_9 898 3099) (Block.part data4_10 0 1526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 898 3099 (by decide +kernel)) (Block.ok.part holds4_10 0 1526 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 229 3767) (Block.part data4_9 0 898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 229 3767 (by decide +kernel)) (Block.ok.part holds4_9 0 898 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_6 3474 522) (Block.add data4_7 (Block.part data4_8 0 229)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 3474 522 (by decide +kernel)) (Block.ok.add holds4_7 (Block.ok.part holds4_8 0 229 (by decide +kernel))))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_5 2830 1167) (Block.part data4_6 0 3474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 2830 1167 (by decide +kernel)) (Block.ok.part holds4_6 0 3474 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 2143 1853) (Block.part data4_5 0 2830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2143 1853 (by decide +kernel)) (Block.ok.part holds4_5 0 2830 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 1552 2445) (Block.part data4_4 0 2143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 1552 2445 (by decide +kernel)) (Block.ok.part holds4_4 0 2143 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 913 3083) (Block.part data4_3 0 1552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 913 3083 (by decide +kernel)) (Block.ok.part holds4_3 0 1552 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 393 3604) (Block.part data4_2 0 913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 393 3604 (by decide +kernel)) (Block.ok.part holds4_2 0 913 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 393 (by decide +kernel)))

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.add (Block.part data3_17 3286 706) data3_18)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_17 3286 706 (by decide +kernel)) holds3_18)

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_16 2682 1310) (Block.part data3_17 0 3286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_16 2682 1310 (by decide +kernel)) (Block.ok.part holds3_17 0 3286 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_15 2013 1978) (Block.part data3_16 0 2682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_15 2013 1978 (by decide +kernel)) (Block.ok.part holds3_16 0 2682 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_14 1381 2611) (Block.part data3_15 0 2013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 1381 2611 (by decide +kernel)) (Block.ok.part holds3_15 0 2013 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_13 688 3304) (Block.part data3_14 0 1381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 688 3304 (by decide +kernel)) (Block.ok.part holds3_14 0 1381 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_12 77 3914) (Block.part data3_13 0 688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 77 3914 (by decide +kernel)) (Block.ok.part holds3_13 0 688 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_10 3204 788) (Block.add data3_11 (Block.part data3_12 0 77)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 3204 788 (by decide +kernel)) (Block.ok.add holds3_11 (Block.ok.part holds3_12 0 77 (by decide +kernel))))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_9 2508 1483) (Block.part data3_10 0 3204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 2508 1483 (by decide +kernel)) (Block.ok.part holds3_10 0 3204 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_8 1762 2230) (Block.part data3_9 0 2508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 1762 2230 (by decide +kernel)) (Block.ok.part holds3_9 0 2508 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_7 981 3011) (Block.part data3_8 0 1762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 981 3011 (by decide +kernel)) (Block.ok.part holds3_8 0 1762 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_6 61 3930) (Block.part data3_7 0 981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 61 3930 (by decide +kernel)) (Block.ok.part holds3_7 0 981 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 3198 794) (Block.add data3_5 (Block.part data3_6 0 61)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3198 794 (by decide +kernel)) (Block.ok.add holds3_5 (Block.ok.part holds3_6 0 61 (by decide +kernel))))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 2329 1662) (Block.part data3_4 0 3198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2329 1662 (by decide +kernel)) (Block.ok.part holds3_4 0 3198 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 1444 2548) (Block.part data3_3 0 2329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1444 2548 (by decide +kernel)) (Block.ok.part holds3_3 0 2329 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 741 3251) (Block.part data3_2 0 1444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 741 3251 (by decide +kernel)) (Block.ok.part holds3_2 0 1444 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 741 (by decide +kernel)))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_14 3106 730) data2_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_14 3106 730 (by decide +kernel)) holds2_15)

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_13 2438 1398) (Block.part data2_14 0 3106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 2438 1398 (by decide +kernel)) (Block.ok.part holds2_14 0 3106 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_12 1913 1922) (Block.part data2_13 0 2438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 1913 1922 (by decide +kernel)) (Block.ok.part holds2_13 0 2438 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_11 1325 2511) (Block.part data2_12 0 1913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 1325 2511 (by decide +kernel)) (Block.ok.part holds2_12 0 1913 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_10 843 2993) (Block.part data2_11 0 1325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 843 2993 (by decide +kernel)) (Block.ok.part holds2_11 0 1325 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_9 292 3543) (Block.part data2_10 0 843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 292 3543 (by decide +kernel)) (Block.ok.part holds2_10 0 843 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 3548 288) (Block.add data2_8 (Block.part data2_9 0 292)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3548 288 (by decide +kernel)) (Block.ok.add holds2_8 (Block.ok.part holds2_9 0 292 (by decide +kernel))))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 3114 721) (Block.part data2_7 0 3548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 3114 721 (by decide +kernel)) (Block.ok.part holds2_7 0 3548 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 2660 1176) (Block.part data2_6 0 3114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2660 1176 (by decide +kernel)) (Block.ok.part holds2_6 0 3114 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 2257 1579) (Block.part data2_5 0 2660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2257 1579 (by decide +kernel)) (Block.ok.part holds2_5 0 2660 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 1769 2066) (Block.part data2_4 0 2257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1769 2066 (by decide +kernel)) (Block.ok.part holds2_4 0 2257 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 1262 2574) (Block.part data2_3 0 1769))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1262 2574 (by decide +kernel)) (Block.ok.part holds2_3 0 1769 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 635 3201) (Block.part data2_2 0 1262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 635 3201 (by decide +kernel)) (Block.ok.part holds2_2 0 1262 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 635 (by decide +kernel)))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_12 3517 372) data1_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 3517 372 (by decide +kernel)) holds1_13)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_11 3190 699) (Block.part data1_12 0 3517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 3190 699 (by decide +kernel)) (Block.ok.part holds1_12 0 3517 (by decide +kernel)))
