module

public import PeakReview.Proofs.Edge16S111.Part00076

/-! Terminal root 16. The kernel checks every transition on 159,907 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S111
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 3785 130) (Block.add data17_3 (Block.part data17_4 0 1707)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 3785 130 (by decide +kernel)) (Block.ok.add holds17_3 (Block.ok.part holds17_4 0 1707 (by decide +kernel))))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1853 2063) (Block.part data17_2 0 3785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1853 2063 (by decide +kernel)) (Block.ok.part holds17_2 0 3785 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1853 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_20 3176 697) data16_21)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 3176 697 (by decide +kernel)) holds16_21)

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_19 2398 1475) (Block.part data16_20 0 3176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 2398 1475 (by decide +kernel)) (Block.ok.part holds16_20 0 3176 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_18 1350 2523) (Block.part data16_19 0 2398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 1350 2523 (by decide +kernel)) (Block.ok.part holds16_19 0 2398 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_17 120 3753) (Block.part data16_18 0 1350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 120 3753 (by decide +kernel)) (Block.ok.part holds16_18 0 1350 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_15 2701 1172) (Block.add data16_16 (Block.part data16_17 0 120)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 2701 1172 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 120 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_14 1332 2541) (Block.part data16_15 0 2701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 1332 2541 (by decide +kernel)) (Block.ok.part holds16_15 0 2701 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 3660 213) (Block.add data16_13 (Block.part data16_14 0 1332)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 3660 213 (by decide +kernel)) (Block.ok.add holds16_13 (Block.ok.part holds16_14 0 1332 (by decide +kernel))))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 2183 1689) (Block.part data16_12 0 3660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 2183 1689 (by decide +kernel)) (Block.ok.part holds16_12 0 3660 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_10 629 3244) (Block.part data16_11 0 2183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 629 3244 (by decide +kernel)) (Block.ok.part holds16_11 0 2183 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 2871 1002) (Block.add data16_9 (Block.part data16_10 0 629)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 2871 1002 (by decide +kernel)) (Block.ok.add holds16_9 (Block.ok.part holds16_10 0 629 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_7 1081 2792) (Block.part data16_8 0 2871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 1081 2792 (by decide +kernel)) (Block.ok.part holds16_8 0 2871 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 3223 650) (Block.add data16_6 (Block.part data16_7 0 1081)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3223 650 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 1081 (by decide +kernel))))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 1563 2310) (Block.part data16_5 0 3223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1563 2310 (by decide +kernel)) (Block.ok.part holds16_5 0 3223 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 3643 230) (Block.add data16_3 (Block.part data16_4 0 1563)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3643 230 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 1563 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1888 1985) (Block.part data16_2 0 3643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1888 1985 (by decide +kernel)) (Block.ok.part holds16_2 0 3643 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1888 (by decide +kernel)))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_14 3573 275) data15_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 3573 275 (by decide +kernel)) holds15_15)

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_13 3238 610) (Block.part data15_14 0 3573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 3238 610 (by decide +kernel)) (Block.ok.part holds15_14 0 3573 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_12 2604 1243) (Block.part data15_13 0 3238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 2604 1243 (by decide +kernel)) (Block.ok.part holds15_13 0 3238 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_11 1674 2174) (Block.part data15_12 0 2604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 1674 2174 (by decide +kernel)) (Block.ok.part holds15_12 0 2604 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 774 3074) (Block.part data15_11 0 1674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 774 3074 (by decide +kernel)) (Block.ok.part holds15_11 0 1674 (by decide +kernel)))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 3739 108) (Block.add data15_9 (Block.part data15_10 0 774)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 3739 108 (by decide +kernel)) (Block.ok.add holds15_9 (Block.ok.part holds15_10 0 774 (by decide +kernel))))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 2741 1107) (Block.part data15_8 0 3739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 2741 1107 (by decide +kernel)) (Block.ok.part holds15_8 0 3739 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 1688 2160) (Block.part data15_7 0 2741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 1688 2160 (by decide +kernel)) (Block.ok.part holds15_7 0 2741 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 682 3166) (Block.part data15_6 0 1688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 682 3166 (by decide +kernel)) (Block.ok.part holds15_6 0 1688 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 3388 460) (Block.add data15_4 (Block.part data15_5 0 682)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 3388 460 (by decide +kernel)) (Block.ok.add holds15_4 (Block.ok.part holds15_5 0 682 (by decide +kernel))))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2183 1665) (Block.part data15_3 0 3388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2183 1665 (by decide +kernel)) (Block.ok.part holds15_3 0 3388 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1276 2572) (Block.part data15_2 0 2183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1276 2572 (by decide +kernel)) (Block.ok.part holds15_2 0 2183 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1276 (by decide +kernel)))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.part data14_12 54 3745)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_12 54 3745 (by decide +kernel))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_11 188 3611) (Block.part data14_12 0 54))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 188 3611 (by decide +kernel)) (Block.ok.part holds14_12 0 54 (by decide +kernel)))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_10 182 3617) (Block.part data14_11 0 188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 182 3617 (by decide +kernel)) (Block.ok.part holds14_11 0 188 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_8 3731 68) (Block.add data14_9 (Block.part data14_10 0 182)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 3731 68 (by decide +kernel)) (Block.ok.add holds14_9 (Block.ok.part holds14_10 0 182 (by decide +kernel))))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_7 3465 334) (Block.part data14_8 0 3731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 3465 334 (by decide +kernel)) (Block.ok.part holds14_8 0 3731 (by decide +kernel)))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_6 3037 762) (Block.part data14_7 0 3465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 3037 762 (by decide +kernel)) (Block.ok.part holds14_7 0 3465 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_5 2676 1123) (Block.part data14_6 0 3037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 2676 1123 (by decide +kernel)) (Block.ok.part holds14_6 0 3037 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 2188 1611) (Block.part data14_5 0 2676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 2188 1611 (by decide +kernel)) (Block.ok.part holds14_5 0 2676 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 1678 2121) (Block.part data14_4 0 2188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 1678 2121 (by decide +kernel)) (Block.ok.part holds14_4 0 2188 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1165 2634) (Block.part data14_3 0 1678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1165 2634 (by decide +kernel)) (Block.ok.part holds14_3 0 1678 (by decide +kernel)))
