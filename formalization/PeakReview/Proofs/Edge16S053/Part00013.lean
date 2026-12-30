module

public import PeakReview.Proofs.Edge16S053.Part00006

/-! Terminal root 16. The kernel checks every transition on 162,899 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S053
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 2393 1294) (Block.part data17_8 0 2984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 2393 1294 (by decide +kernel)) (Block.ok.part holds17_8 0 2984 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 1797 1889) (Block.part data17_7 0 2393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1797 1889 (by decide +kernel)) (Block.ok.part holds17_7 0 2393 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 1296 2391) (Block.part data17_6 0 1797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 1296 2391 (by decide +kernel)) (Block.ok.part holds17_6 0 1797 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 772 2914) (Block.part data17_5 0 1296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 772 2914 (by decide +kernel)) (Block.ok.part holds17_5 0 1296 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 319 3368) (Block.part data17_4 0 772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 319 3368 (by decide +kernel)) (Block.ok.part holds17_4 0 772 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 53 3633) (Block.part data17_3 0 319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 53 3633 (by decide +kernel)) (Block.ok.part holds17_3 0 319 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3577 109) (Block.add data17_1 (Block.part data17_2 0 53)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3577 109 (by decide +kernel)) (Block.ok.add holds17_1 (Block.ok.part holds17_2 0 53 (by decide +kernel))))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3577)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3577 (by decide +kernel))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_7 3270 615) data16_8)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 3270 615 (by decide +kernel)) holds16_8)

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_6 2727 1158) (Block.part data16_7 0 3270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2727 1158 (by decide +kernel)) (Block.ok.part holds16_7 0 3270 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 2236 1649) (Block.part data16_6 0 2727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 2236 1649 (by decide +kernel)) (Block.ok.part holds16_6 0 2727 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 1576 2309) (Block.part data16_5 0 2236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1576 2309 (by decide +kernel)) (Block.ok.part holds16_5 0 2236 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 1050 2835) (Block.part data16_4 0 1576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 1050 2835 (by decide +kernel)) (Block.ok.part holds16_4 0 1576 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 516 3369) (Block.part data16_3 0 1050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 516 3369 (by decide +kernel)) (Block.ok.part holds16_3 0 1050 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 159 3726) (Block.part data16_2 0 516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 159 3726 (by decide +kernel)) (Block.ok.part holds16_2 0 516 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 159 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 2380 1341) data15_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 2380 1341 (by decide +kernel)) holds15_7)

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 1244 2477) (Block.part data15_6 0 2380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 1244 2477 (by decide +kernel)) (Block.ok.part holds15_6 0 2380 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 3692 29) (Block.add data15_4 (Block.part data15_5 0 1244)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 3692 29 (by decide +kernel)) (Block.ok.add holds15_4 (Block.ok.part holds15_5 0 1244 (by decide +kernel))))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2363 1358) (Block.part data15_3 0 3692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2363 1358 (by decide +kernel)) (Block.ok.part holds15_3 0 3692 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1026 2695) (Block.part data15_2 0 2363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1026 2695 (by decide +kernel)) (Block.ok.part holds15_2 0 2363 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1026 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 3098 865) data14_5)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 3098 865 (by decide +kernel)) holds14_5)

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 2270 1693) (Block.part data14_4 0 3098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 2270 1693 (by decide +kernel)) (Block.ok.part holds14_4 0 3098 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1479 2484) (Block.part data14_3 0 2270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1479 2484 (by decide +kernel)) (Block.ok.part holds14_3 0 2270 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 661 3302) (Block.part data14_2 0 1479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 661 3302 (by decide +kernel)) (Block.ok.part holds14_2 0 1479 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 661 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2856 895) data13_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2856 895 (by decide +kernel)) holds13_4)

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1918 1833) (Block.part data13_3 0 2856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1918 1833 (by decide +kernel)) (Block.ok.part holds13_3 0 2856 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 902 2849) (Block.part data13_2 0 1918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 902 2849 (by decide +kernel)) (Block.ok.part holds13_2 0 1918 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 902 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.part data12_3 186 3718)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_3 186 3718 (by decide +kernel))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 296 3608) (Block.part data12_3 0 186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 296 3608 (by decide +kernel)) (Block.ok.part holds12_3 0 186 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 296 3608) (Block.part data12_2 0 296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 296 3608 (by decide +kernel)) (Block.ok.part holds12_2 0 296 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 296 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_3 636 3324)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 636 3324 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_2 1285 2674) (Block.part data11_3 0 636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 1285 2674 (by decide +kernel)) (Block.ok.part holds11_3 0 636 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 2046 1913) (Block.part data11_2 0 1285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2046 1913 (by decide +kernel)) (Block.ok.part holds11_2 0 1285 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 3013 946) (Block.part data11_1 0 2046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3013 946 (by decide +kernel)) (Block.ok.part holds11_1 0 2046 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 3013)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 3013 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 2389 1013) data10_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 2389 1013 (by decide +kernel)) holds10_4)

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 1469 1933) (Block.part data10_3 0 2389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 1469 1933 (by decide +kernel)) (Block.ok.part holds10_3 0 2389 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 613 2789) (Block.part data10_2 0 1469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 613 2789 (by decide +kernel)) (Block.ok.part holds10_2 0 1469 (by decide +kernel)))
