module

public import PeakReview.Proofs.Edge16S103.Part00013

/-! Terminal root 16. The kernel checks every transition on 165,118 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S103
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.part data20_4 98 3187)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_4 98 3187 (by decide +kernel))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 708 3190) (Block.part data20_4 0 98))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 708 3190 (by decide +kernel)) (Block.ok.part holds20_4 0 98 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 1405 2492) (Block.part data20_3 0 708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1405 2492 (by decide +kernel)) (Block.ok.part holds20_3 0 708 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 2139 1759) (Block.part data20_2 0 1405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 2139 1759 (by decide +kernel)) (Block.ok.part holds20_2 0 1405 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2940 957) (Block.part data20_1 0 2139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2940 957 (by decide +kernel)) (Block.ok.part holds20_1 0 2139 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2940)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2940 (by decide +kernel))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.part data19_21 855 2999)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_21 855 2999 (by decide +kernel))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_20 1562 2291) (Block.part data19_21 0 855))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 1562 2291 (by decide +kernel)) (Block.ok.part holds19_21 0 855 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_19 2159 1694) (Block.part data19_20 0 1562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 2159 1694 (by decide +kernel)) (Block.ok.part holds19_20 0 1562 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_18 2539 1315) (Block.part data19_19 0 2159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 2539 1315 (by decide +kernel)) (Block.ok.part holds19_19 0 2159 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_17 2756 1097) (Block.part data19_18 0 2539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 2756 1097 (by decide +kernel)) (Block.ok.part holds19_18 0 2539 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_16 2643 1210) (Block.part data19_17 0 2756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 2643 1210 (by decide +kernel)) (Block.ok.part holds19_17 0 2756 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_15 2763 1091) (Block.part data19_16 0 2643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 2763 1091 (by decide +kernel)) (Block.ok.part holds19_16 0 2643 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_14 2663 1190) (Block.part data19_15 0 2763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2663 1190 (by decide +kernel)) (Block.ok.part holds19_15 0 2763 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_13 2465 1388) (Block.part data19_14 0 2663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 2465 1388 (by decide +kernel)) (Block.ok.part holds19_14 0 2663 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_12 2319 1535) (Block.part data19_13 0 2465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 2319 1535 (by decide +kernel)) (Block.ok.part holds19_13 0 2465 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_11 2186 1667) (Block.part data19_12 0 2319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 2186 1667 (by decide +kernel)) (Block.ok.part holds19_12 0 2319 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_10 2050 1803) (Block.part data19_11 0 2186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 2050 1803 (by decide +kernel)) (Block.ok.part holds19_11 0 2186 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_9 1724 2130) (Block.part data19_10 0 2050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 1724 2130 (by decide +kernel)) (Block.ok.part holds19_10 0 2050 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 1494 2359) (Block.part data19_9 0 1724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 1494 2359 (by decide +kernel)) (Block.ok.part holds19_9 0 1724 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 1198 2655) (Block.part data19_8 0 1494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 1198 2655 (by decide +kernel)) (Block.ok.part holds19_8 0 1494 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 1008 2846) (Block.part data19_7 0 1198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 1008 2846 (by decide +kernel)) (Block.ok.part holds19_7 0 1198 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 848 3005) (Block.part data19_6 0 1008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 848 3005 (by decide +kernel)) (Block.ok.part holds19_6 0 1008 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 597 3256) (Block.part data19_5 0 848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 597 3256 (by decide +kernel)) (Block.ok.part holds19_5 0 848 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 419 3435) (Block.part data19_4 0 597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 419 3435 (by decide +kernel)) (Block.ok.part holds19_4 0 597 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 190 3663) (Block.part data19_3 0 419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 190 3663 (by decide +kernel)) (Block.ok.part holds19_3 0 419 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 94 3759) (Block.part data19_2 0 190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 94 3759 (by decide +kernel)) (Block.ok.part holds19_2 0 190 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 94))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 94 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.part data18_21 205 3741)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_21 205 3741 (by decide +kernel))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_20 329 3617) (Block.part data18_21 0 205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 329 3617 (by decide +kernel)) (Block.ok.part holds18_21 0 205 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_19 410 3536) (Block.part data18_20 0 329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 410 3536 (by decide +kernel)) (Block.ok.part holds18_20 0 329 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_18 300 3646) (Block.part data18_19 0 410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 300 3646 (by decide +kernel)) (Block.ok.part holds18_19 0 410 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_17 77 3869) (Block.part data18_18 0 300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 77 3869 (by decide +kernel)) (Block.ok.part holds18_18 0 300 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_15 3496 450) (Block.add data18_16 (Block.part data18_17 0 77)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 3496 450 (by decide +kernel)) (Block.ok.add holds18_16 (Block.ok.part holds18_17 0 77 (by decide +kernel))))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_14 2939 1007) (Block.part data18_15 0 3496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 2939 1007 (by decide +kernel)) (Block.ok.part holds18_15 0 3496 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 2227 1719) (Block.part data18_14 0 2939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 2227 1719 (by decide +kernel)) (Block.ok.part holds18_14 0 2939 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 1453 2493) (Block.part data18_13 0 2227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 1453 2493 (by decide +kernel)) (Block.ok.part holds18_13 0 2227 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 746 3199) (Block.part data18_12 0 1453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 746 3199 (by decide +kernel)) (Block.ok.part holds18_12 0 1453 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 3761 185) (Block.add data18_10 (Block.part data18_11 0 746)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3761 185 (by decide +kernel)) (Block.ok.add holds18_10 (Block.ok.part holds18_11 0 746 (by decide +kernel))))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 2792 1154) (Block.part data18_9 0 3761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2792 1154 (by decide +kernel)) (Block.ok.part holds18_9 0 3761 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 1891 2055) (Block.part data18_8 0 2792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1891 2055 (by decide +kernel)) (Block.ok.part holds18_8 0 2792 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 920 3026) (Block.part data18_7 0 1891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 920 3026 (by decide +kernel)) (Block.ok.part holds18_7 0 1891 (by decide +kernel)))
