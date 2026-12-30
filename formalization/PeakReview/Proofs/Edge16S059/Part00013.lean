module

public import PeakReview.Proofs.Edge16S059.Part00006

/-! Terminal root 16. The kernel checks every transition on 162,782 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S059
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.part data19_12 162 3753)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_12 162 3753 (by decide +kernel))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_11 364 3626) (Block.part data19_12 0 162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 364 3626 (by decide +kernel)) (Block.ok.part holds19_12 0 162 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_10 583 3406) (Block.part data19_11 0 364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 583 3406 (by decide +kernel)) (Block.ok.part holds19_11 0 364 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_9 999 2991) (Block.part data19_10 0 583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 999 2991 (by decide +kernel)) (Block.ok.part holds19_10 0 583 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_8 1538 2451) (Block.part data19_9 0 999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 1538 2451 (by decide +kernel)) (Block.ok.part holds19_9 0 999 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_7 2199 1790) (Block.part data19_8 0 1538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 2199 1790 (by decide +kernel)) (Block.ok.part holds19_8 0 1538 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_6 2819 1171) (Block.part data19_7 0 2199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 2819 1171 (by decide +kernel)) (Block.ok.part holds19_7 0 2199 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_5 3337 652) (Block.part data19_6 0 2819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3337 652 (by decide +kernel)) (Block.ok.part holds19_6 0 2819 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_4 3906 84) (Block.part data19_5 0 3337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3906 84 (by decide +kernel)) (Block.ok.part holds19_5 0 3337 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.part data19_4 366 3540)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_4 366 3540 (by decide +kernel))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 1000 2989) (Block.part data19_4 0 366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1000 2989 (by decide +kernel)) (Block.ok.part holds19_4 0 366 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 1686 2304) (Block.part data19_3 0 1000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1686 2304 (by decide +kernel)) (Block.ok.part holds19_3 0 1000 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 2224 1765) (Block.part data19_2 0 1686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 2224 1765 (by decide +kernel)) (Block.ok.part holds19_2 0 1686 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2873 1116) (Block.part data19_1 0 2224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2873 1116 (by decide +kernel)) (Block.ok.part holds19_1 0 2224 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2873)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2873 (by decide +kernel))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_14 3258 607) data18_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3258 607 (by decide +kernel)) holds18_15)

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_13 2869 997) (Block.part data18_14 0 3258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 2869 997 (by decide +kernel)) (Block.ok.part holds18_14 0 3258 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_12 2359 1506) (Block.part data18_13 0 2869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2359 1506 (by decide +kernel)) (Block.ok.part holds18_13 0 2869 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_11 2075 1791) (Block.part data18_12 0 2359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 2075 1791 (by decide +kernel)) (Block.ok.part holds18_12 0 2359 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_10 1824 2041) (Block.part data18_11 0 2075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 1824 2041 (by decide +kernel)) (Block.ok.part holds18_11 0 2075 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_9 1639 2227) (Block.part data18_10 0 1824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 1639 2227 (by decide +kernel)) (Block.ok.part holds18_10 0 1824 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_8 1233 2632) (Block.part data18_9 0 1639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 1233 2632 (by decide +kernel)) (Block.ok.part holds18_9 0 1639 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 747 3119) (Block.part data18_8 0 1233))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 747 3119 (by decide +kernel)) (Block.ok.part holds18_8 0 1233 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 364 3501) (Block.part data18_7 0 747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 364 3501 (by decide +kernel)) (Block.ok.part holds18_7 0 747 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 121 3745) (Block.part data18_6 0 364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 121 3745 (by decide +kernel)) (Block.ok.part holds18_6 0 364 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 3701 165) (Block.add data18_4 (Block.part data18_5 0 121)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3701 165 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 121 (by decide +kernel))))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 3514 351) (Block.part data18_3 0 3701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 3514 351 (by decide +kernel)) (Block.ok.part holds18_3 0 3701 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 3293 573) (Block.part data18_2 0 3514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 3293 573 (by decide +kernel)) (Block.ok.part holds18_2 0 3514 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3377 488) (Block.part data18_1 0 3293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3377 488 (by decide +kernel)) (Block.ok.part holds18_1 0 3293 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3377)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3377 (by decide +kernel))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_13 3339 552) data17_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 3339 552 (by decide +kernel)) holds17_14)

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_12 2974 918) (Block.part data17_13 0 3339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 2974 918 (by decide +kernel)) (Block.ok.part holds17_13 0 3339 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_11 2550 1341) (Block.part data17_12 0 2974))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2550 1341 (by decide +kernel)) (Block.ok.part holds17_12 0 2974 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_10 2088 1803) (Block.part data17_11 0 2550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 2088 1803 (by decide +kernel)) (Block.ok.part holds17_11 0 2550 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_9 1783 2109) (Block.part data17_10 0 2088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 1783 2109 (by decide +kernel)) (Block.ok.part holds17_10 0 2088 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_8 1587 2304) (Block.part data17_9 0 1783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 1587 2304 (by decide +kernel)) (Block.ok.part holds17_9 0 1783 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 1254 2638) (Block.part data17_8 0 1587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1254 2638 (by decide +kernel)) (Block.ok.part holds17_8 0 1587 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 932 2959) (Block.part data17_7 0 1254))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 932 2959 (by decide +kernel)) (Block.ok.part holds17_7 0 1254 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 871 3020) (Block.part data17_6 0 932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 871 3020 (by decide +kernel)) (Block.ok.part holds17_6 0 932 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 575 3317) (Block.part data17_5 0 871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 575 3317 (by decide +kernel)) (Block.ok.part holds17_5 0 871 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 304 3587) (Block.part data17_4 0 575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 304 3587 (by decide +kernel)) (Block.ok.part holds17_4 0 575 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 161 3731) (Block.part data17_3 0 304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 161 3731 (by decide +kernel)) (Block.ok.part holds17_3 0 304 (by decide +kernel)))
