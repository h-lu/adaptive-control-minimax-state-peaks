module

public import PeakReview.Proofs.Press8.Part00229

/-! Terminal root 8. The kernel checks every transition on 145,730 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds32_31 : Block.ok 8 data32_31 :=
  Block.pass (b := (Block.add (Block.part data33_36 1024 3054) (Block.part data33_37 0 1640))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_36 1024 3054 (by decide +kernel)) (Block.ok.part holds33_37 0 1640 (by decide +kernel)))

theorem holds32_30 : Block.ok 8 data32_30 :=
  Block.pass (b := (Block.add (Block.part data33_35 411 3667) (Block.part data33_36 0 1024))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_35 411 3667 (by decide +kernel)) (Block.ok.part holds33_36 0 1024 (by decide +kernel)))

theorem holds32_29 : Block.ok 8 data32_29 :=
  Block.pass (b := (Block.add (Block.part data33_33 3826 252) (Block.add data33_34 (Block.part data33_35 0 411)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_33 3826 252 (by decide +kernel)) (Block.ok.add holds33_34 (Block.ok.part holds33_35 0 411 (by decide +kernel))))

theorem holds32_28 : Block.ok 8 data32_28 :=
  Block.pass (b := (Block.add (Block.part data33_32 3148 930) (Block.part data33_33 0 3826))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_32 3148 930 (by decide +kernel)) (Block.ok.part holds33_33 0 3826 (by decide +kernel)))

theorem holds32_27 : Block.ok 8 data32_27 :=
  Block.pass (b := (Block.add (Block.part data33_31 2269 1809) (Block.part data33_32 0 3148))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_31 2269 1809 (by decide +kernel)) (Block.ok.part holds33_32 0 3148 (by decide +kernel)))

theorem holds32_26 : Block.ok 8 data32_26 :=
  Block.pass (b := (Block.add (Block.part data33_30 1470 2608) (Block.part data33_31 0 2269))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_30 1470 2608 (by decide +kernel)) (Block.ok.part holds33_31 0 2269 (by decide +kernel)))

theorem holds32_25 : Block.ok 8 data32_25 :=
  Block.pass (b := (Block.add (Block.part data33_29 605 3473) (Block.part data33_30 0 1470))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_29 605 3473 (by decide +kernel)) (Block.ok.part holds33_30 0 1470 (by decide +kernel)))

theorem holds32_24 : Block.ok 8 data32_24 :=
  Block.pass (b := (Block.add (Block.part data33_27 3828 250) (Block.add data33_28 (Block.part data33_29 0 605)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_27 3828 250 (by decide +kernel)) (Block.ok.add holds33_28 (Block.ok.part holds33_29 0 605 (by decide +kernel))))

theorem holds32_23 : Block.ok 8 data32_23 :=
  Block.pass (b := (Block.add (Block.part data33_26 2977 1101) (Block.part data33_27 0 3828))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_26 2977 1101 (by decide +kernel)) (Block.ok.part holds33_27 0 3828 (by decide +kernel)))

theorem holds32_22 : Block.ok 8 data32_22 :=
  Block.pass (b := (Block.add (Block.part data33_25 2207 1871) (Block.part data33_26 0 2977))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_25 2207 1871 (by decide +kernel)) (Block.ok.part holds33_26 0 2977 (by decide +kernel)))

theorem holds32_21 : Block.ok 8 data32_21 :=
  Block.pass (b := (Block.add (Block.part data33_24 1401 2677) (Block.part data33_25 0 2207))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_24 1401 2677 (by decide +kernel)) (Block.ok.part holds33_25 0 2207 (by decide +kernel)))

theorem holds32_20 : Block.ok 8 data32_20 :=
  Block.pass (b := (Block.add (Block.part data33_23 639 3439) (Block.part data33_24 0 1401))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_23 639 3439 (by decide +kernel)) (Block.ok.part holds33_24 0 1401 (by decide +kernel)))

theorem holds32_19 : Block.ok 8 data32_19 :=
  Block.pass (b := (Block.add (Block.part data33_21 3950 128) (Block.add data33_22 (Block.part data33_23 0 639)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_21 3950 128 (by decide +kernel)) (Block.ok.add holds33_22 (Block.ok.part holds33_23 0 639 (by decide +kernel))))

theorem holds32_18 : Block.ok 8 data32_18 :=
  Block.pass (b := (Block.add (Block.part data33_20 3224 854) (Block.part data33_21 0 3950))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_20 3224 854 (by decide +kernel)) (Block.ok.part holds33_21 0 3950 (by decide +kernel)))

theorem holds32_17 : Block.ok 8 data32_17 :=
  Block.pass (b := (Block.add (Block.part data33_19 2538 1540) (Block.part data33_20 0 3224))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_19 2538 1540 (by decide +kernel)) (Block.ok.part holds33_20 0 3224 (by decide +kernel)))

theorem holds32_16 : Block.ok 8 data32_16 :=
  Block.pass (b := (Block.add (Block.part data33_18 1906 2172) (Block.part data33_19 0 2538))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_18 1906 2172 (by decide +kernel)) (Block.ok.part holds33_19 0 2538 (by decide +kernel)))

theorem holds32_15 : Block.ok 8 data32_15 :=
  Block.pass (b := (Block.add (Block.part data33_17 1316 2762) (Block.part data33_18 0 1906))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_17 1316 2762 (by decide +kernel)) (Block.ok.part holds33_18 0 1906 (by decide +kernel)))

theorem holds32_14 : Block.ok 8 data32_14 :=
  Block.pass (b := (Block.add (Block.part data33_16 686 3392) (Block.part data33_17 0 1316))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_16 686 3392 (by decide +kernel)) (Block.ok.part holds33_17 0 1316 (by decide +kernel)))

theorem holds32_13 : Block.ok 8 data32_13 :=
  Block.pass (b := (Block.add (Block.part data33_14 4041 37) (Block.add data33_15 (Block.part data33_16 0 686)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_14 4041 37 (by decide +kernel)) (Block.ok.add holds33_15 (Block.ok.part holds33_16 0 686 (by decide +kernel))))

theorem holds32_12 : Block.ok 8 data32_12 :=
  Block.pass (b := (Block.add (Block.part data33_13 3300 778) (Block.part data33_14 0 4041))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_13 3300 778 (by decide +kernel)) (Block.ok.part holds33_14 0 4041 (by decide +kernel)))

theorem holds32_11 : Block.ok 8 data32_11 :=
  Block.pass (b := (Block.add (Block.part data33_12 2596 1482) (Block.part data33_13 0 3300))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_12 2596 1482 (by decide +kernel)) (Block.ok.part holds33_13 0 3300 (by decide +kernel)))

theorem holds32_10 : Block.ok 8 data32_10 :=
  Block.pass (b := (Block.add (Block.part data33_11 1925 2153) (Block.part data33_12 0 2596))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_11 1925 2153 (by decide +kernel)) (Block.ok.part holds33_12 0 2596 (by decide +kernel)))

theorem holds32_9 : Block.ok 8 data32_9 :=
  Block.pass (b := (Block.add (Block.part data33_10 1304 2774) (Block.part data33_11 0 1925))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_10 1304 2774 (by decide +kernel)) (Block.ok.part holds33_11 0 1925 (by decide +kernel)))

theorem holds32_8 : Block.ok 8 data32_8 :=
  Block.pass (b := (Block.add (Block.part data33_9 707 3371) (Block.part data33_10 0 1304))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_9 707 3371 (by decide +kernel)) (Block.ok.part holds33_10 0 1304 (by decide +kernel)))

theorem holds32_7 : Block.ok 8 data32_7 :=
  Block.pass (b := (Block.add (Block.part data33_8 7 4071) (Block.part data33_9 0 707))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_8 7 4071 (by decide +kernel)) (Block.ok.part holds33_9 0 707 (by decide +kernel)))

theorem holds32_6 : Block.ok 8 data32_6 :=
  Block.pass (b := (Block.add (Block.part data33_6 3580 498) (Block.add data33_7 (Block.part data33_8 0 7)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_6 3580 498 (by decide +kernel)) (Block.ok.add holds33_7 (Block.ok.part holds33_8 0 7 (by decide +kernel))))

theorem holds32_5 : Block.ok 8 data32_5 :=
  Block.pass (b := (Block.add (Block.part data33_5 2977 1101) (Block.part data33_6 0 3580))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_5 2977 1101 (by decide +kernel)) (Block.ok.part holds33_6 0 3580 (by decide +kernel)))

theorem holds32_4 : Block.ok 8 data32_4 :=
  Block.pass (b := (Block.add (Block.part data33_4 2562 1516) (Block.part data33_5 0 2977))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_4 2562 1516 (by decide +kernel)) (Block.ok.part holds33_5 0 2977 (by decide +kernel)))

theorem holds32_3 : Block.ok 8 data32_3 :=
  Block.pass (b := (Block.add (Block.part data33_3 1888 2190) (Block.part data33_4 0 2562))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_3 1888 2190 (by decide +kernel)) (Block.ok.part holds33_4 0 2562 (by decide +kernel)))

theorem holds32_2 : Block.ok 8 data32_2 :=
  Block.pass (b := (Block.add (Block.part data33_2 1286 2792) (Block.part data33_3 0 1888))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_2 1286 2792 (by decide +kernel)) (Block.ok.part holds33_3 0 1888 (by decide +kernel)))

theorem holds32_1 : Block.ok 8 data32_1 :=
  Block.pass (b := (Block.add (Block.part data33_1 718 3360) (Block.part data33_2 0 1286))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_1 718 3360 (by decide +kernel)) (Block.ok.part holds33_2 0 1286 (by decide +kernel)))

theorem holds32_0 : Block.ok 8 data32_0 :=
  Block.pass (b := (Block.add data33_0 (Block.part data33_1 0 718))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds33_0 (Block.ok.part holds33_1 0 718 (by decide +kernel)))

theorem holds31_60 : Block.ok 8 data31_60 :=
  Block.pass (b := (Block.add (Block.part data32_71 3850 198) data32_72)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_71 3850 198 (by decide +kernel)) holds32_72)

theorem holds31_59 : Block.ok 8 data31_59 :=
  Block.pass (b := (Block.add (Block.part data32_70 3263 786) (Block.part data32_71 0 3850))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_70 3263 786 (by decide +kernel)) (Block.ok.part holds32_71 0 3850 (by decide +kernel)))

theorem holds31_58 : Block.ok 8 data31_58 :=
  Block.pass (b := (Block.add (Block.part data32_69 2549 1499) (Block.part data32_70 0 3263))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_69 2549 1499 (by decide +kernel)) (Block.ok.part holds32_70 0 3263 (by decide +kernel)))

theorem holds31_57 : Block.ok 8 data31_57 :=
  Block.pass (b := (Block.add (Block.part data32_68 1738 2311) (Block.part data32_69 0 2549))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_68 1738 2311 (by decide +kernel)) (Block.ok.part holds32_69 0 2549 (by decide +kernel)))
