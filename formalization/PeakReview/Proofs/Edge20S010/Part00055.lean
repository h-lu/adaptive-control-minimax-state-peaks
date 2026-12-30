module

public import PeakReview.Proofs.Edge20S010.Part00048

/-! Terminal root 20. The kernel checks every transition on 164,651 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_18 : Block.ok 20 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_21 3988 18) (Block.add data15_22 (Block.part data15_23 0 971)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 3988 18 (by decide +kernel)) (Block.ok.add holds15_22 (Block.ok.part holds15_23 0 971 (by decide +kernel))))

theorem holds14_17 : Block.ok 20 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_20 3007 999) (Block.part data15_21 0 3988))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 3007 999 (by decide +kernel)) (Block.ok.part holds15_21 0 3988 (by decide +kernel)))

theorem holds14_16 : Block.ok 20 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_19 2015 1990) (Block.part data15_20 0 3007))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 2015 1990 (by decide +kernel)) (Block.ok.part holds15_20 0 3007 (by decide +kernel)))

theorem holds14_15 : Block.ok 20 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_18 978 3028) (Block.part data15_19 0 2015))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 978 3028 (by decide +kernel)) (Block.ok.part holds15_19 0 2015 (by decide +kernel)))

theorem holds14_14 : Block.ok 20 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_17 3 4003) (Block.part data15_18 0 978))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 3 4003 (by decide +kernel)) (Block.ok.part holds15_18 0 978 (by decide +kernel)))

theorem holds14_13 : Block.ok 20 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_15 3061 944) (Block.add data15_16 (Block.part data15_17 0 3)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 3061 944 (by decide +kernel)) (Block.ok.add holds15_16 (Block.ok.part holds15_17 0 3 (by decide +kernel))))

theorem holds14_12 : Block.ok 20 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_14 2225 1781) (Block.part data15_15 0 3061))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 2225 1781 (by decide +kernel)) (Block.ok.part holds15_15 0 3061 (by decide +kernel)))

theorem holds14_11 : Block.ok 20 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_13 1271 2735) (Block.part data15_14 0 2225))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 1271 2735 (by decide +kernel)) (Block.ok.part holds15_14 0 2225 (by decide +kernel)))

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_12 368 3638) (Block.part data15_13 0 1271))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 368 3638 (by decide +kernel)) (Block.ok.part holds15_13 0 1271 (by decide +kernel)))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_10 3361 645) (Block.add data15_11 (Block.part data15_12 0 368)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 3361 645 (by decide +kernel)) (Block.ok.add holds15_11 (Block.ok.part holds15_12 0 368 (by decide +kernel))))

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 2375 1631) (Block.part data15_10 0 3361))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 2375 1631 (by decide +kernel)) (Block.ok.part holds15_10 0 3361 (by decide +kernel)))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 1675 2331) (Block.part data15_9 0 2375))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 1675 2331 (by decide +kernel)) (Block.ok.part holds15_9 0 2375 (by decide +kernel)))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 884 3121) (Block.part data15_8 0 1675))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 884 3121 (by decide +kernel)) (Block.ok.part holds15_8 0 1675 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 142 3864) (Block.part data15_7 0 884))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 142 3864 (by decide +kernel)) (Block.ok.part holds15_7 0 884 (by decide +kernel)))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 3426 580) (Block.add data15_5 (Block.part data15_6 0 142)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 3426 580 (by decide +kernel)) (Block.ok.add holds15_5 (Block.ok.part holds15_6 0 142 (by decide +kernel))))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 2645 1360) (Block.part data15_4 0 3426))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 2645 1360 (by decide +kernel)) (Block.ok.part holds15_4 0 3426 (by decide +kernel)))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 1915 2091) (Block.part data15_3 0 2645))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 1915 2091 (by decide +kernel)) (Block.ok.part holds15_3 0 2645 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1014 2992) (Block.part data15_2 0 1915))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1014 2992 (by decide +kernel)) (Block.ok.part holds15_2 0 1915 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1014))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1014 (by decide +kernel)))

theorem holds13_16 : Block.ok 20 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_20 2716 1185) data14_21)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 2716 1185 (by decide +kernel)) holds14_21)

theorem holds13_15 : Block.ok 20 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_19 1603 2298) (Block.part data14_20 0 2716))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 1603 2298 (by decide +kernel)) (Block.ok.part holds14_20 0 2716 (by decide +kernel)))

theorem holds13_14 : Block.ok 20 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_18 524 3377) (Block.part data14_19 0 1603))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 524 3377 (by decide +kernel)) (Block.ok.part holds14_19 0 1603 (by decide +kernel)))

theorem holds13_13 : Block.ok 20 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_16 3216 685) (Block.add data14_17 (Block.part data14_18 0 524)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 3216 685 (by decide +kernel)) (Block.ok.add holds14_17 (Block.ok.part holds14_18 0 524 (by decide +kernel))))

theorem holds13_12 : Block.ok 20 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_15 1846 2055) (Block.part data14_16 0 3216))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 1846 2055 (by decide +kernel)) (Block.ok.part holds14_16 0 3216 (by decide +kernel)))

theorem holds13_11 : Block.ok 20 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_14 550 3352) (Block.part data14_15 0 1846))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 550 3352 (by decide +kernel)) (Block.ok.part holds14_15 0 1846 (by decide +kernel)))

theorem holds13_10 : Block.ok 20 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_12 3227 674) (Block.add data14_13 (Block.part data14_14 0 550)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 3227 674 (by decide +kernel)) (Block.ok.add holds14_13 (Block.ok.part holds14_14 0 550 (by decide +kernel))))

theorem holds13_9 : Block.ok 20 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_11 1939 1962) (Block.part data14_12 0 3227))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 1939 1962 (by decide +kernel)) (Block.ok.part holds14_12 0 3227 (by decide +kernel)))

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 555 3346) (Block.part data14_11 0 1939))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 555 3346 (by decide +kernel)) (Block.ok.part holds14_11 0 1939 (by decide +kernel)))

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 3026 875) (Block.add data14_9 (Block.part data14_10 0 555)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 3026 875 (by decide +kernel)) (Block.ok.add holds14_9 (Block.ok.part holds14_10 0 555 (by decide +kernel))))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 1830 2072) (Block.part data14_8 0 3026))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 1830 2072 (by decide +kernel)) (Block.ok.part holds14_8 0 3026 (by decide +kernel)))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 769 3132) (Block.part data14_7 0 1830))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 769 3132 (by decide +kernel)) (Block.ok.part holds14_7 0 1830 (by decide +kernel)))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 3694 207) (Block.add data14_5 (Block.part data14_6 0 769)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 3694 207 (by decide +kernel)) (Block.ok.add holds14_5 (Block.ok.part holds14_6 0 769 (by decide +kernel))))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 2936 965) (Block.part data14_4 0 3694))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 2936 965 (by decide +kernel)) (Block.ok.part holds14_4 0 3694 (by decide +kernel)))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2044 1857) (Block.part data14_3 0 2936))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2044 1857 (by decide +kernel)) (Block.ok.part holds14_3 0 2936 (by decide +kernel)))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1029 2872) (Block.part data14_2 0 2044))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1029 2872 (by decide +kernel)) (Block.ok.part holds14_2 0 2044 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1029))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1029 (by decide +kernel)))

theorem holds12_12 : Block.ok 20 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_15 2536 1380) data13_16)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 2536 1380 (by decide +kernel)) holds13_16)

theorem holds12_11 : Block.ok 20 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_14 1128 2788) (Block.part data13_15 0 2536))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 1128 2788 (by decide +kernel)) (Block.ok.part holds13_15 0 2536 (by decide +kernel)))

theorem holds12_10 : Block.ok 20 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_12 3689 227) (Block.add data13_13 (Block.part data13_14 0 1128)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 3689 227 (by decide +kernel)) (Block.ok.add holds13_13 (Block.ok.part holds13_14 0 1128 (by decide +kernel))))

theorem holds12_9 : Block.ok 20 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_11 2281 1635) (Block.part data13_12 0 3689))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 2281 1635 (by decide +kernel)) (Block.ok.part holds13_12 0 3689 (by decide +kernel)))

theorem holds12_8 : Block.ok 20 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_10 860 3057) (Block.part data13_11 0 2281))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 860 3057 (by decide +kernel)) (Block.ok.part holds13_11 0 2281 (by decide +kernel)))

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 3459 457) (Block.add data13_9 (Block.part data13_10 0 860)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 3459 457 (by decide +kernel)) (Block.ok.add holds13_9 (Block.ok.part holds13_10 0 860 (by decide +kernel))))
