module

public import PeakReview.Proofs.Edge16S020.Part00076

/-! Terminal root 16. The kernel checks every transition on 165,007 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_11 3066 950) (Block.add data16_12 (Block.part data16_13 0 437)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 3066 950 (by decide +kernel)) (Block.ok.add holds16_12 (Block.ok.part holds16_13 0 437 (by decide +kernel))))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 1823 2192) (Block.part data16_11 0 3066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 1823 2192 (by decide +kernel)) (Block.ok.part holds16_11 0 3066 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 659 3357) (Block.part data16_10 0 1823))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 659 3357 (by decide +kernel)) (Block.ok.part holds16_10 0 1823 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 3370 645) (Block.add data16_8 (Block.part data16_9 0 659)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 3370 645 (by decide +kernel)) (Block.ok.add holds16_8 (Block.ok.part holds16_9 0 659 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 2183 1833) (Block.part data16_7 0 3370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2183 1833 (by decide +kernel)) (Block.ok.part holds16_7 0 3370 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 979 3036) (Block.part data16_6 0 2183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 979 3036 (by decide +kernel)) (Block.ok.part holds16_6 0 2183 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 3689 327) (Block.add data16_4 (Block.part data16_5 0 979)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 3689 327 (by decide +kernel)) (Block.ok.add holds16_4 (Block.ok.part holds16_5 0 979 (by decide +kernel))))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2409 1606) (Block.part data16_3 0 3689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2409 1606 (by decide +kernel)) (Block.ok.part holds16_3 0 3689 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1192 2824) (Block.part data16_2 0 2409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1192 2824 (by decide +kernel)) (Block.ok.part holds16_2 0 2409 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1192 (by decide +kernel)))

theorem holds14_17 : Block.ok 16 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_23 2332 1623) data15_24)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 2332 1623 (by decide +kernel)) holds15_24)

theorem holds14_16 : Block.ok 16 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_22 642 3314) (Block.part data15_23 0 2332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 642 3314 (by decide +kernel)) (Block.ok.part holds15_23 0 2332 (by decide +kernel)))

theorem holds14_15 : Block.ok 16 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_20 2858 1098) (Block.add data15_21 (Block.part data15_22 0 642)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 2858 1098 (by decide +kernel)) (Block.ok.add holds15_21 (Block.ok.part holds15_22 0 642 (by decide +kernel))))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_19 1118 2837) (Block.part data15_20 0 2858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 1118 2837 (by decide +kernel)) (Block.ok.part holds15_20 0 2858 (by decide +kernel)))

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_17 3409 546) (Block.add data15_18 (Block.part data15_19 0 1118)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 3409 546 (by decide +kernel)) (Block.ok.add holds15_18 (Block.ok.part holds15_19 0 1118 (by decide +kernel))))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_16 1738 2217) (Block.part data15_17 0 3409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 1738 2217 (by decide +kernel)) (Block.ok.part holds15_17 0 3409 (by decide +kernel)))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_15 123 3833) (Block.part data15_16 0 1738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 123 3833 (by decide +kernel)) (Block.ok.part holds15_16 0 1738 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_13 2482 1474) (Block.add data15_14 (Block.part data15_15 0 123)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 2482 1474 (by decide +kernel)) (Block.ok.add holds15_14 (Block.ok.part holds15_15 0 123 (by decide +kernel))))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_12 809 3146) (Block.part data15_13 0 2482))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 809 3146 (by decide +kernel)) (Block.ok.part holds15_13 0 2482 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 3211 744) (Block.add data15_11 (Block.part data15_12 0 809)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 3211 744 (by decide +kernel)) (Block.ok.add holds15_11 (Block.ok.part holds15_12 0 809 (by decide +kernel))))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 1800 2156) (Block.part data15_10 0 3211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 1800 2156 (by decide +kernel)) (Block.ok.part holds15_10 0 3211 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 376 3579) (Block.part data15_9 0 1800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 376 3579 (by decide +kernel)) (Block.ok.part holds15_9 0 1800 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 3036 920) (Block.add data15_7 (Block.part data15_8 0 376)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 3036 920 (by decide +kernel)) (Block.ok.add holds15_7 (Block.ok.part holds15_8 0 376 (by decide +kernel))))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 1588 2367) (Block.part data15_6 0 3036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 1588 2367 (by decide +kernel)) (Block.ok.part holds15_6 0 3036 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 96 3860) (Block.part data15_5 0 1588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 96 3860 (by decide +kernel)) (Block.ok.part holds15_5 0 1588 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2656 1300) (Block.add data15_3 (Block.part data15_4 0 96)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2656 1300 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 96 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1328 2627) (Block.part data15_2 0 2656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1328 2627 (by decide +kernel)) (Block.ok.part holds15_2 0 2656 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1328 (by decide +kernel)))

theorem holds13_13 : Block.ok 16 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_16 2850 1119) data14_17)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 2850 1119 (by decide +kernel)) holds14_17)

theorem holds13_12 : Block.ok 16 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_15 1819 2151) (Block.part data14_16 0 2850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 1819 2151 (by decide +kernel)) (Block.ok.part holds14_16 0 2850 (by decide +kernel)))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_14 744 3225) (Block.part data14_15 0 1819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 744 3225 (by decide +kernel)) (Block.ok.part holds14_15 0 1819 (by decide +kernel)))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_12 3673 297) (Block.add data14_13 (Block.part data14_14 0 744)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 3673 297 (by decide +kernel)) (Block.ok.add holds14_13 (Block.ok.part holds14_14 0 744 (by decide +kernel))))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_11 2505 1464) (Block.part data14_12 0 3673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 2505 1464 (by decide +kernel)) (Block.ok.part holds14_12 0 3673 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 1345 2625) (Block.part data14_11 0 2505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 1345 2625 (by decide +kernel)) (Block.ok.part holds14_11 0 2505 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 148 3821) (Block.part data14_10 0 1345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 148 3821 (by decide +kernel)) (Block.ok.part holds14_10 0 1345 (by decide +kernel)))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 2956 1014) (Block.add data14_8 (Block.part data14_9 0 148)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 2956 1014 (by decide +kernel)) (Block.ok.add holds14_8 (Block.ok.part holds14_9 0 148 (by decide +kernel))))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 1738 2231) (Block.part data14_7 0 2956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 1738 2231 (by decide +kernel)) (Block.ok.part holds14_7 0 2956 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 547 3423) (Block.part data14_6 0 1738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 547 3423 (by decide +kernel)) (Block.ok.part holds14_6 0 1738 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 3320 649) (Block.add data14_4 (Block.part data14_5 0 547)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 3320 649 (by decide +kernel)) (Block.ok.add holds14_4 (Block.ok.part holds14_5 0 547 (by decide +kernel))))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2177 1793) (Block.part data14_3 0 3320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2177 1793 (by decide +kernel)) (Block.ok.part holds14_3 0 3320 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1134 2835) (Block.part data14_2 0 2177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1134 2835 (by decide +kernel)) (Block.ok.part holds14_2 0 2177 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1134 (by decide +kernel)))
