module

public import PeakReview.Proofs.Edge20S020.Part00013

/-! Terminal root 20. The kernel checks every transition on 161,744 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S020
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_8 2456 1358) (Block.part data17_9 0 3126))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 2456 1358 (by decide +kernel)) (Block.ok.part holds17_9 0 3126 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 1877 1937) (Block.part data17_8 0 2456))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1877 1937 (by decide +kernel)) (Block.ok.part holds17_8 0 2456 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 1249 2565) (Block.part data17_7 0 1877))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1249 2565 (by decide +kernel)) (Block.ok.part holds17_7 0 1877 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 728 3086) (Block.part data17_6 0 1249))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 728 3086 (by decide +kernel)) (Block.ok.part holds17_6 0 1249 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 319 3495) (Block.part data17_5 0 728))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 319 3495 (by decide +kernel)) (Block.ok.part holds17_5 0 728 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 126 3688) (Block.part data17_4 0 319))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 126 3688 (by decide +kernel)) (Block.ok.part holds17_4 0 319 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 3713 101) (Block.add data17_2 (Block.part data17_3 0 126)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 3713 101 (by decide +kernel)) (Block.ok.add holds17_2 (Block.ok.part holds17_3 0 126 (by decide +kernel))))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3653 161) (Block.part data17_1 0 3713))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3653 161 (by decide +kernel)) (Block.ok.part holds17_1 0 3713 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3653)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3653 (by decide +kernel))

theorem holds15_13 : Block.ok 20 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_14 3637 311) data16_15)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 3637 311 (by decide +kernel)) holds16_15)

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_13 2990 957) (Block.part data16_14 0 3637))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 2990 957 (by decide +kernel)) (Block.ok.part holds16_14 0 3637 (by decide +kernel)))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_12 2194 1754) (Block.part data16_13 0 2990))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 2194 1754 (by decide +kernel)) (Block.ok.part holds16_13 0 2990 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_11 1466 2482) (Block.part data16_12 0 2194))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1466 2482 (by decide +kernel)) (Block.ok.part holds16_12 0 2194 (by decide +kernel)))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_10 764 3183) (Block.part data16_11 0 1466))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 764 3183 (by decide +kernel)) (Block.ok.part holds16_11 0 1466 (by decide +kernel)))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_8 3714 233) (Block.add data16_9 (Block.part data16_10 0 764)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 3714 233 (by decide +kernel)) (Block.ok.add holds16_9 (Block.ok.part holds16_10 0 764 (by decide +kernel))))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_7 2839 1109) (Block.part data16_8 0 3714))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 2839 1109 (by decide +kernel)) (Block.ok.part holds16_8 0 3714 (by decide +kernel)))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_6 2110 1838) (Block.part data16_7 0 2839))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2110 1838 (by decide +kernel)) (Block.ok.part holds16_7 0 2839 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 1413 2534) (Block.part data16_6 0 2110))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 1413 2534 (by decide +kernel)) (Block.ok.part holds16_6 0 2110 (by decide +kernel)))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 809 3139) (Block.part data16_5 0 1413))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 809 3139 (by decide +kernel)) (Block.ok.part holds16_5 0 1413 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 396 3552) (Block.part data16_4 0 809))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 396 3552 (by decide +kernel)) (Block.ok.part holds16_4 0 809 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 132 3815) (Block.part data16_3 0 396))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 132 3815 (by decide +kernel)) (Block.ok.part holds16_3 0 396 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 8 3940) (Block.part data16_2 0 132))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 8 3940 (by decide +kernel)) (Block.ok.part holds16_2 0 132 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 8))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 8 (by decide +kernel)))

theorem holds14_11 : Block.ok 20 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_12 3337 524) data15_13)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 3337 524 (by decide +kernel)) holds15_13)

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_11 2570 1291) (Block.part data15_12 0 3337))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 2570 1291 (by decide +kernel)) (Block.ok.part holds15_12 0 3337 (by decide +kernel)))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_10 1714 2146) (Block.part data15_11 0 2570))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 1714 2146 (by decide +kernel)) (Block.ok.part holds15_11 0 2570 (by decide +kernel)))

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 864 2997) (Block.part data15_10 0 1714))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 864 2997 (by decide +kernel)) (Block.ok.part holds15_10 0 1714 (by decide +kernel)))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_7 3823 37) (Block.add data15_8 (Block.part data15_9 0 864)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 3823 37 (by decide +kernel)) (Block.ok.add holds15_8 (Block.ok.part holds15_9 0 864 (by decide +kernel))))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_6 2907 954) (Block.part data15_7 0 3823))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 2907 954 (by decide +kernel)) (Block.ok.part holds15_7 0 3823 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_5 2135 1726) (Block.part data15_6 0 2907))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 2135 1726 (by decide +kernel)) (Block.ok.part holds15_6 0 2907 (by decide +kernel)))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 1428 2433) (Block.part data15_5 0 2135))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 1428 2433 (by decide +kernel)) (Block.ok.part holds15_5 0 2135 (by decide +kernel)))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 768 3092) (Block.part data15_4 0 1428))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 768 3092 (by decide +kernel)) (Block.ok.part holds15_4 0 1428 (by decide +kernel)))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 271 3590) (Block.part data15_3 0 768))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 271 3590 (by decide +kernel)) (Block.ok.part holds15_3 0 768 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_0 3854 6) (Block.add data15_1 (Block.part data15_2 0 271)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_0 3854 6 (by decide +kernel)) (Block.ok.add holds15_1 (Block.ok.part holds15_2 0 271 (by decide +kernel))))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.part data15_0 0 3854)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 0 3854 (by decide +kernel))

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 2625 1072) data14_11)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 2625 1072 (by decide +kernel)) holds14_11)

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 1248 2450) (Block.part data14_10 0 2625))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 1248 2450 (by decide +kernel)) (Block.ok.part holds14_10 0 2625 (by decide +kernel)))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 3562 136) (Block.add data14_8 (Block.part data14_9 0 1248)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 3562 136 (by decide +kernel)) (Block.ok.add holds14_8 (Block.ok.part holds14_9 0 1248 (by decide +kernel))))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 2079 1618) (Block.part data14_7 0 3562))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 2079 1618 (by decide +kernel)) (Block.ok.part holds14_7 0 3562 (by decide +kernel)))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 634 3063) (Block.part data14_6 0 2079))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 634 3063 (by decide +kernel)) (Block.ok.part holds14_6 0 2079 (by decide +kernel)))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 3063 634) (Block.add data14_4 (Block.part data14_5 0 634)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 3063 634 (by decide +kernel)) (Block.ok.add holds14_4 (Block.ok.part holds14_5 0 634 (by decide +kernel))))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1810 1888) (Block.part data14_3 0 3063))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1810 1888 (by decide +kernel)) (Block.ok.part holds14_3 0 3063 (by decide +kernel)))
