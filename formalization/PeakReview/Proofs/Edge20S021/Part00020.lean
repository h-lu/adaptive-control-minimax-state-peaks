module

public import PeakReview.Proofs.Edge20S021.Part00013

/-! Terminal root 20. The kernel checks every transition on 165,197 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S021
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 3071 797) (Block.part data18_7 0 3315))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 3071 797 (by decide +kernel)) (Block.ok.part holds18_7 0 3315 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 2879 989) (Block.part data18_6 0 3071))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 2879 989 (by decide +kernel)) (Block.ok.part holds18_6 0 3071 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 2357 1512) (Block.part data18_5 0 2879))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 2357 1512 (by decide +kernel)) (Block.ok.part holds18_5 0 2879 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 1785 2083) (Block.part data18_4 0 2357))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 1785 2083 (by decide +kernel)) (Block.ok.part holds18_4 0 2357 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 1109 2760) (Block.part data18_3 0 1785))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1109 2760 (by decide +kernel)) (Block.ok.part holds18_3 0 1785 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 327 3541) (Block.part data18_2 0 1109))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 327 3541 (by decide +kernel)) (Block.ok.part holds18_2 0 1109 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 327))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 327 (by decide +kernel)))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_16 3572 410) data17_17)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 3572 410 (by decide +kernel)) holds17_17)

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_15 3001 982) (Block.part data17_16 0 3572))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 3001 982 (by decide +kernel)) (Block.ok.part holds17_16 0 3572 (by decide +kernel)))

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_14 2433 1549) (Block.part data17_15 0 3001))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 2433 1549 (by decide +kernel)) (Block.ok.part holds17_15 0 3001 (by decide +kernel)))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_13 1902 2080) (Block.part data17_14 0 2433))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 1902 2080 (by decide +kernel)) (Block.ok.part holds17_14 0 2433 (by decide +kernel)))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_12 1334 2649) (Block.part data17_13 0 1902))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 1334 2649 (by decide +kernel)) (Block.ok.part holds17_13 0 1902 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_11 891 3091) (Block.part data17_12 0 1334))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 891 3091 (by decide +kernel)) (Block.ok.part holds17_12 0 1334 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_10 381 3602) (Block.part data17_11 0 891))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 381 3602 (by decide +kernel)) (Block.ok.part holds17_11 0 891 (by decide +kernel)))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 60 3922) (Block.part data17_10 0 381))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 60 3922 (by decide +kernel)) (Block.ok.part holds17_10 0 381 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 3819 164) (Block.add data17_8 (Block.part data17_9 0 60)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3819 164 (by decide +kernel)) (Block.ok.add holds17_8 (Block.ok.part holds17_9 0 60 (by decide +kernel))))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 3521 461) (Block.part data17_7 0 3819))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 3521 461 (by decide +kernel)) (Block.ok.part holds17_7 0 3819 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 3035 948) (Block.part data17_6 0 3521))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 3035 948 (by decide +kernel)) (Block.ok.part holds17_6 0 3521 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 2438 1544) (Block.part data17_5 0 3035))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 2438 1544 (by decide +kernel)) (Block.ok.part holds17_5 0 3035 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 1815 2167) (Block.part data17_4 0 2438))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 1815 2167 (by decide +kernel)) (Block.ok.part holds17_4 0 2438 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 1148 2835) (Block.part data17_3 0 1815))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 1148 2835 (by decide +kernel)) (Block.ok.part holds17_3 0 1815 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 554 3428) (Block.part data17_2 0 1148))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 554 3428 (by decide +kernel)) (Block.ok.part holds17_2 0 1148 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 554))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 554 (by decide +kernel)))

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_14 3128 828) data16_15)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 3128 828 (by decide +kernel)) holds16_15)

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_13 2301 1655) (Block.part data16_14 0 3128))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 2301 1655 (by decide +kernel)) (Block.ok.part holds16_14 0 3128 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_12 1420 2537) (Block.part data16_13 0 2301))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 1420 2537 (by decide +kernel)) (Block.ok.part holds16_13 0 2301 (by decide +kernel)))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_11 431 3525) (Block.part data16_12 0 1420))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 431 3525 (by decide +kernel)) (Block.ok.part holds16_12 0 1420 (by decide +kernel)))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_9 3437 520) (Block.add data16_10 (Block.part data16_11 0 431)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 3437 520 (by decide +kernel)) (Block.ok.add holds16_10 (Block.ok.part holds16_11 0 431 (by decide +kernel))))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_8 2506 1450) (Block.part data16_9 0 3437))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 2506 1450 (by decide +kernel)) (Block.ok.part holds16_9 0 3437 (by decide +kernel)))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 1614 2342) (Block.part data16_8 0 2506))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 1614 2342 (by decide +kernel)) (Block.ok.part holds16_8 0 2506 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 804 3153) (Block.part data16_7 0 1614))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 804 3153 (by decide +kernel)) (Block.ok.part holds16_7 0 1614 (by decide +kernel)))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 3862 94) (Block.add data16_5 (Block.part data16_6 0 804)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 3862 94 (by decide +kernel)) (Block.ok.add holds16_5 (Block.ok.part holds16_6 0 804 (by decide +kernel))))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 2890 1067) (Block.part data16_4 0 3862))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 2890 1067 (by decide +kernel)) (Block.ok.part holds16_4 0 3862 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 1952 2004) (Block.part data16_3 0 2890))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 1952 2004 (by decide +kernel)) (Block.ok.part holds16_3 0 2890 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 902 3054) (Block.part data16_2 0 1952))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 902 3054 (by decide +kernel)) (Block.ok.part holds16_2 0 1952 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 902))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 902 (by decide +kernel)))

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_11 3564 417) data15_12)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 3564 417 (by decide +kernel)) holds15_12)

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_10 2973 1007) (Block.part data15_11 0 3564))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 2973 1007 (by decide +kernel)) (Block.ok.part holds15_11 0 3564 (by decide +kernel)))

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 2338 1643) (Block.part data15_10 0 2973))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 2338 1643 (by decide +kernel)) (Block.ok.part holds15_10 0 2973 (by decide +kernel)))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 1549 2431) (Block.part data15_9 0 2338))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 1549 2431 (by decide +kernel)) (Block.ok.part holds15_9 0 2338 (by decide +kernel)))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 781 3200) (Block.part data15_8 0 1549))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 781 3200 (by decide +kernel)) (Block.ok.part holds15_8 0 1549 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 10 3970) (Block.part data15_7 0 781))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 10 3970 (by decide +kernel)) (Block.ok.part holds15_7 0 781 (by decide +kernel)))
