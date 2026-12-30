module

public import PeakReview.Proofs.Edge16S069.Part00075

/-! Terminal root 16. The kernel checks every transition on 165,324 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_16 : Block.ok 16 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_22 88 3905) (Block.part data15_23 0 1806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 88 3905 (by decide +kernel)) (Block.ok.part holds15_23 0 1806 (by decide +kernel)))

theorem holds14_15 : Block.ok 16 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_20 2475 1518) (Block.add data15_21 (Block.part data15_22 0 88)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 2475 1518 (by decide +kernel)) (Block.ok.add holds15_21 (Block.ok.part holds15_22 0 88 (by decide +kernel))))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_19 875 3118) (Block.part data15_20 0 2475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 875 3118 (by decide +kernel)) (Block.ok.part holds15_20 0 2475 (by decide +kernel)))

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_17 3460 534) (Block.add data15_18 (Block.part data15_19 0 875)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 3460 534 (by decide +kernel)) (Block.ok.add holds15_18 (Block.ok.part holds15_19 0 875 (by decide +kernel))))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_16 1951 2042) (Block.part data15_17 0 3460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 1951 2042 (by decide +kernel)) (Block.ok.part holds15_17 0 3460 (by decide +kernel)))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_15 383 3610) (Block.part data15_16 0 1951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 383 3610 (by decide +kernel)) (Block.ok.part holds15_16 0 1951 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_13 2898 1095) (Block.add data15_14 (Block.part data15_15 0 383)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 2898 1095 (by decide +kernel)) (Block.ok.add holds15_14 (Block.ok.part holds15_15 0 383 (by decide +kernel))))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_12 1325 2668) (Block.part data15_13 0 2898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 1325 2668 (by decide +kernel)) (Block.ok.part holds15_13 0 2898 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 3857 137) (Block.add data15_11 (Block.part data15_12 0 1325)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 3857 137 (by decide +kernel)) (Block.ok.add holds15_11 (Block.ok.part holds15_12 0 1325 (by decide +kernel))))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 2326 1667) (Block.part data15_10 0 3857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 2326 1667 (by decide +kernel)) (Block.ok.part holds15_10 0 3857 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 915 3078) (Block.part data15_9 0 2326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 915 3078 (by decide +kernel)) (Block.ok.part holds15_9 0 2326 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 3493 500) (Block.add data15_7 (Block.part data15_8 0 915)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 3493 500 (by decide +kernel)) (Block.ok.add holds15_7 (Block.ok.part holds15_8 0 915 (by decide +kernel))))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 1882 2111) (Block.part data15_6 0 3493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 1882 2111 (by decide +kernel)) (Block.ok.part holds15_6 0 3493 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 283 3710) (Block.part data15_5 0 1882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 283 3710 (by decide +kernel)) (Block.ok.part holds15_5 0 1882 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2782 1211) (Block.add data15_3 (Block.part data15_4 0 283)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2782 1211 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 283 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1379 2614) (Block.part data15_2 0 2782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1379 2614 (by decide +kernel)) (Block.ok.part holds15_2 0 2782 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1379 (by decide +kernel)))

theorem holds13_17 : Block.ok 16 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_21 2942 1070) data14_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 2942 1070 (by decide +kernel)) holds14_22)

theorem holds13_16 : Block.ok 16 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_20 1856 2156) (Block.part data14_21 0 2942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 1856 2156 (by decide +kernel)) (Block.ok.part holds14_21 0 2942 (by decide +kernel)))

theorem holds13_15 : Block.ok 16 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_19 706 3307) (Block.part data14_20 0 1856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 706 3307 (by decide +kernel)) (Block.ok.part holds14_20 0 1856 (by decide +kernel)))

theorem holds13_14 : Block.ok 16 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_17 3608 404) (Block.add data14_18 (Block.part data14_19 0 706)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 3608 404 (by decide +kernel)) (Block.ok.add holds14_18 (Block.ok.part holds14_19 0 706 (by decide +kernel))))

theorem holds13_13 : Block.ok 16 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_16 2467 1546) (Block.part data14_17 0 3608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 2467 1546 (by decide +kernel)) (Block.ok.part holds14_17 0 3608 (by decide +kernel)))

theorem holds13_12 : Block.ok 16 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_15 1390 2622) (Block.part data14_16 0 2467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 1390 2622 (by decide +kernel)) (Block.ok.part holds14_16 0 2467 (by decide +kernel)))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_14 355 3657) (Block.part data14_15 0 1390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 355 3657 (by decide +kernel)) (Block.ok.part holds14_15 0 1390 (by decide +kernel)))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_12 3279 733) (Block.add data14_13 (Block.part data14_14 0 355)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 3279 733 (by decide +kernel)) (Block.ok.add holds14_13 (Block.ok.part holds14_14 0 355 (by decide +kernel))))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_11 2115 1897) (Block.part data14_12 0 3279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 2115 1897 (by decide +kernel)) (Block.ok.part holds14_12 0 3279 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 938 3074) (Block.part data14_11 0 2115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 938 3074 (by decide +kernel)) (Block.ok.part holds14_11 0 2115 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 3710 302) (Block.add data14_9 (Block.part data14_10 0 938)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 3710 302 (by decide +kernel)) (Block.ok.add holds14_9 (Block.ok.part holds14_10 0 938 (by decide +kernel))))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 2588 1424) (Block.part data14_8 0 3710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 2588 1424 (by decide +kernel)) (Block.ok.part holds14_8 0 3710 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 1440 2573) (Block.part data14_7 0 2588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 1440 2573 (by decide +kernel)) (Block.ok.part holds14_7 0 2588 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 261 3751) (Block.part data14_6 0 1440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 261 3751 (by decide +kernel)) (Block.ok.part holds14_6 0 1440 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 3217 796) (Block.add data14_4 (Block.part data14_5 0 261)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 3217 796 (by decide +kernel)) (Block.ok.add holds14_4 (Block.ok.part holds14_5 0 261 (by decide +kernel))))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2166 1846) (Block.part data14_3 0 3217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2166 1846 (by decide +kernel)) (Block.ok.part holds14_3 0 3217 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1046 2966) (Block.part data14_2 0 2166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1046 2966 (by decide +kernel)) (Block.ok.part holds14_2 0 2166 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1046 (by decide +kernel)))

theorem holds12_14 : Block.ok 16 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_16 2995 878) data13_17)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 2995 878 (by decide +kernel)) holds13_17)

theorem holds12_13 : Block.ok 16 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_15 2104 1768) (Block.part data13_16 0 2995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 2104 1768 (by decide +kernel)) (Block.ok.part holds13_16 0 2995 (by decide +kernel)))

theorem holds12_12 : Block.ok 16 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_14 1154 2719) (Block.part data13_15 0 2104))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 1154 2719 (by decide +kernel)) (Block.ok.part holds13_15 0 2104 (by decide +kernel)))

theorem holds12_11 : Block.ok 16 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_13 343 3530) (Block.part data13_14 0 1154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 343 3530 (by decide +kernel)) (Block.ok.part holds13_14 0 1154 (by decide +kernel)))

theorem holds12_10 : Block.ok 16 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_11 3397 476) (Block.add data13_12 (Block.part data13_13 0 343)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 3397 476 (by decide +kernel)) (Block.ok.add holds13_12 (Block.ok.part holds13_13 0 343 (by decide +kernel))))

theorem holds12_9 : Block.ok 16 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_10 2692 1180) (Block.part data13_11 0 3397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 2692 1180 (by decide +kernel)) (Block.ok.part holds13_11 0 3397 (by decide +kernel)))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_9 1956 1917) (Block.part data13_10 0 2692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 1956 1917 (by decide +kernel)) (Block.ok.part holds13_10 0 2692 (by decide +kernel)))
