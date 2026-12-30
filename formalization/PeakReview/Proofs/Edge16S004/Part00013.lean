module

public import PeakReview.Proofs.Edge16S004.Part00006

/-! Terminal root 16. The kernel checks every transition on 164,977 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 2869)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 2869 (by decide +kernel))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_8 2726 906) data17_9)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 2726 906 (by decide +kernel)) holds17_9)

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 1998 1634) (Block.part data17_8 0 2726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1998 1634 (by decide +kernel)) (Block.ok.part holds17_8 0 2726 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 1325 2308) (Block.part data17_7 0 1998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1325 2308 (by decide +kernel)) (Block.ok.part holds17_7 0 1998 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 862 2770) (Block.part data17_6 0 1325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 862 2770 (by decide +kernel)) (Block.ok.part holds17_6 0 1325 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 408 3224) (Block.part data17_5 0 862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 408 3224 (by decide +kernel)) (Block.ok.part holds17_5 0 862 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 146 3487) (Block.part data17_4 0 408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 146 3487 (by decide +kernel)) (Block.ok.part holds17_4 0 408 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 3587 45) (Block.add data17_2 (Block.part data17_3 0 146)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 3587 45 (by decide +kernel)) (Block.ok.add holds17_2 (Block.ok.part holds17_3 0 146 (by decide +kernel))))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3567 65) (Block.part data17_1 0 3587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3567 65 (by decide +kernel)) (Block.ok.part holds17_1 0 3587 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3567)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3567 (by decide +kernel))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_7 3137 872) data16_8)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 3137 872 (by decide +kernel)) holds16_8)

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_6 2371 1638) (Block.part data16_7 0 3137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2371 1638 (by decide +kernel)) (Block.ok.part holds16_7 0 3137 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 1668 2341) (Block.part data16_6 0 2371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 1668 2341 (by decide +kernel)) (Block.ok.part holds16_6 0 2371 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 1067 2943) (Block.part data16_5 0 1668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1067 2943 (by decide +kernel)) (Block.ok.part holds16_5 0 1668 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 565 3444) (Block.part data16_4 0 1067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 565 3444 (by decide +kernel)) (Block.ok.part holds16_4 0 1067 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 131 3878) (Block.part data16_3 0 565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 131 3878 (by decide +kernel)) (Block.ok.part holds16_3 0 565 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_0 3940 69) (Block.add data16_1 (Block.part data16_2 0 131)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_0 3940 69 (by decide +kernel)) (Block.ok.add holds16_1 (Block.ok.part holds16_2 0 131 (by decide +kernel))))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.part data16_0 0 3940)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 0 3940 (by decide +kernel))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_6 3544 454) data15_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 3544 454 (by decide +kernel)) holds15_7)

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_5 2789 1209) (Block.part data15_6 0 3544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 2789 1209 (by decide +kernel)) (Block.ok.part holds15_6 0 3544 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 2123 1875) (Block.part data15_5 0 2789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 2123 1875 (by decide +kernel)) (Block.ok.part holds15_5 0 2789 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 1519 2479) (Block.part data15_4 0 2123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 1519 2479 (by decide +kernel)) (Block.ok.part holds15_4 0 2123 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 960 3038) (Block.part data15_3 0 1519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 960 3038 (by decide +kernel)) (Block.ok.part holds15_3 0 1519 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 451 3547) (Block.part data15_2 0 960))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 451 3547 (by decide +kernel)) (Block.ok.part holds15_2 0 960 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 451 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_5 3093 625) data14_6)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 3093 625 (by decide +kernel)) holds14_6)

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 2404 1314) (Block.part data14_5 0 3093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 2404 1314 (by decide +kernel)) (Block.ok.part holds14_5 0 3093 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 1649 2068) (Block.part data14_4 0 2404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 1649 2068 (by decide +kernel)) (Block.ok.part holds14_4 0 2404 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 999 2719) (Block.part data14_3 0 1649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 999 2719 (by decide +kernel)) (Block.ok.part holds14_3 0 1649 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 398 3320) (Block.part data14_2 0 999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 398 3320 (by decide +kernel)) (Block.ok.part holds14_2 0 999 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 398 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 2672 779) data13_5)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 2672 779 (by decide +kernel)) holds13_5)

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 1885 1566) (Block.part data13_4 0 2672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 1885 1566 (by decide +kernel)) (Block.ok.part holds13_4 0 2672 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1196 2255) (Block.part data13_3 0 1885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1196 2255 (by decide +kernel)) (Block.ok.part holds13_3 0 1885 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 624 2827) (Block.part data13_2 0 1196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 624 2827 (by decide +kernel)) (Block.ok.part holds13_2 0 1196 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 624 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.part data12_4 57 3201)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_4 57 3201 (by decide +kernel))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 109 3148) (Block.part data12_4 0 57))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 109 3148 (by decide +kernel)) (Block.ok.part holds12_4 0 57 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 74 3184) (Block.part data12_3 0 109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 74 3184 (by decide +kernel)) (Block.ok.part holds12_3 0 109 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 123 3134) (Block.part data12_2 0 74))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 123 3134 (by decide +kernel)) (Block.ok.part holds12_2 0 74 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 123 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_4 235 3029)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 235 3029 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_3 301 2962) (Block.part data11_4 0 235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 301 2962 (by decide +kernel)) (Block.ok.part holds11_4 0 235 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_2 131 3133) (Block.part data11_3 0 301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 131 3133 (by decide +kernel)) (Block.ok.part holds11_3 0 301 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_1 40 3223) (Block.part data11_2 0 131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 40 3223 (by decide +kernel)) (Block.ok.part holds11_2 0 131 (by decide +kernel)))
