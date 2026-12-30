module

public import PeakReview.Proofs.Edge20S019.Part00013

/-! Terminal root 20. The kernel checks every transition on 162,175 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S019
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_11 50 3752) (Block.part data16_12 0 1375))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 50 3752 (by decide +kernel)) (Block.ok.part holds16_12 0 1375 (by decide +kernel)))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_9 2570 1232) (Block.add data16_10 (Block.part data16_11 0 50)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 2570 1232 (by decide +kernel)) (Block.ok.add holds16_10 (Block.ok.part holds16_11 0 50 (by decide +kernel))))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_8 1326 2476) (Block.part data16_9 0 2570))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 1326 2476 (by decide +kernel)) (Block.ok.part holds16_9 0 2570 (by decide +kernel)))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 150 3651) (Block.part data16_8 0 1326))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 150 3651 (by decide +kernel)) (Block.ok.part holds16_8 0 1326 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 2776 1026) (Block.add data16_6 (Block.part data16_7 0 150)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 2776 1026 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 150 (by decide +kernel))))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 1881 1921) (Block.part data16_5 0 2776))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1881 1921 (by decide +kernel)) (Block.ok.part holds16_5 0 2776 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 1132 2670) (Block.part data16_4 0 1881))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 1132 2670 (by decide +kernel)) (Block.ok.part holds16_4 0 1881 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 785 3017) (Block.part data16_3 0 1132))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 785 3017 (by decide +kernel)) (Block.ok.part holds16_3 0 1132 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 416 3386) (Block.part data16_2 0 785))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 416 3386 (by decide +kernel)) (Block.ok.part holds16_2 0 785 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 416))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 416 (by decide +kernel)))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_10 3075 956) data15_11)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 3075 956 (by decide +kernel)) holds15_11)

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 1861 2171) (Block.part data15_10 0 3075))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 1861 2171 (by decide +kernel)) (Block.ok.part holds15_10 0 3075 (by decide +kernel)))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 718 3313) (Block.part data15_9 0 1861))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 718 3313 (by decide +kernel)) (Block.ok.part holds15_9 0 1861 (by decide +kernel)))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_6 3709 322) (Block.add data15_7 (Block.part data15_8 0 718)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 3709 322 (by decide +kernel)) (Block.ok.add holds15_7 (Block.ok.part holds15_8 0 718 (by decide +kernel))))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_5 2790 1241) (Block.part data15_6 0 3709))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 2790 1241 (by decide +kernel)) (Block.ok.part holds15_6 0 3709 (by decide +kernel)))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 1977 2055) (Block.part data15_5 0 2790))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 1977 2055 (by decide +kernel)) (Block.ok.part holds15_5 0 2790 (by decide +kernel)))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 1388 2643) (Block.part data15_4 0 1977))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 1388 2643 (by decide +kernel)) (Block.ok.part holds15_4 0 1977 (by decide +kernel)))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 886 3146) (Block.part data15_3 0 1388))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 886 3146 (by decide +kernel)) (Block.ok.part holds15_3 0 1388 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 523 3508) (Block.part data15_2 0 886))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 523 3508 (by decide +kernel)) (Block.ok.part holds15_2 0 886 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 523))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 523 (by decide +kernel)))

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_8 3198 718) data14_9)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 3198 718 (by decide +kernel)) holds14_9)

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_7 2487 1429) (Block.part data14_8 0 3198))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 2487 1429 (by decide +kernel)) (Block.ok.part holds14_8 0 3198 (by decide +kernel)))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_6 1857 2059) (Block.part data14_7 0 2487))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 1857 2059 (by decide +kernel)) (Block.ok.part holds14_7 0 2487 (by decide +kernel)))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_5 1248 2667) (Block.part data14_6 0 1857))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 1248 2667 (by decide +kernel)) (Block.ok.part holds14_6 0 1857 (by decide +kernel)))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 807 3109) (Block.part data14_5 0 1248))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 807 3109 (by decide +kernel)) (Block.ok.part holds14_5 0 1248 (by decide +kernel)))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 581 3335) (Block.part data14_4 0 807))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 581 3335 (by decide +kernel)) (Block.ok.part holds14_4 0 807 (by decide +kernel)))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 489 3427) (Block.part data14_3 0 581))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 489 3427 (by decide +kernel)) (Block.ok.part holds14_3 0 581 (by decide +kernel)))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 331 3585) (Block.part data14_2 0 489))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 331 3585 (by decide +kernel)) (Block.ok.part holds14_2 0 489 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 331))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 331 (by decide +kernel)))

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_7 3240 383) data13_8)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 3240 383 (by decide +kernel)) holds13_8)

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_6 2715 909) (Block.part data13_7 0 3240))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 2715 909 (by decide +kernel)) (Block.ok.part holds13_7 0 3240 (by decide +kernel)))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 2221 1402) (Block.part data13_6 0 2715))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 2221 1402 (by decide +kernel)) (Block.ok.part holds13_6 0 2715 (by decide +kernel)))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 1766 1858) (Block.part data13_5 0 2221))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 1766 1858 (by decide +kernel)) (Block.ok.part holds13_5 0 2221 (by decide +kernel)))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 1351 2272) (Block.part data13_4 0 1766))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 1351 2272 (by decide +kernel)) (Block.ok.part holds13_4 0 1766 (by decide +kernel)))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1125 2499) (Block.part data13_3 0 1351))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1125 2499 (by decide +kernel)) (Block.ok.part holds13_3 0 1351 (by decide +kernel)))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 645 2978) (Block.part data13_2 0 1125))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 645 2978 (by decide +kernel)) (Block.ok.part holds13_2 0 1125 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 645))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 645 (by decide +kernel)))

theorem holds11_8 : Block.ok 20 data11_8 :=
  Block.pass (b := (Block.part data12_7 333 3596)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_7 333 3596 (by decide +kernel))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_6 891 3037) (Block.part data12_7 0 333))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 891 3037 (by decide +kernel)) (Block.ok.part holds12_7 0 333 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_5 1459 2470) (Block.part data12_6 0 891))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 1459 2470 (by decide +kernel)) (Block.ok.part holds12_6 0 891 (by decide +kernel)))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_4 1839 2089) (Block.part data12_5 0 1459))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 1839 2089 (by decide +kernel)) (Block.ok.part holds12_5 0 1459 (by decide +kernel)))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_3 2291 1638) (Block.part data12_4 0 1839))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2291 1638 (by decide +kernel)) (Block.ok.part holds12_4 0 1839 (by decide +kernel)))
