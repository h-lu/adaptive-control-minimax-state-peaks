module

public import PeakReview.Proofs.Edge16S102.Part00083

/-! Terminal root 16. The kernel checks every transition on 158,996 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1145 2713) (Block.part data15_2 0 2344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1145 2713 (by decide +kernel)) (Block.ok.part holds15_2 0 2344 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1145 (by decide +kernel)))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_11 3169 578) data14_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 3169 578 (by decide +kernel)) holds14_12)

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_10 2709 1037) (Block.part data14_11 0 3169))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 2709 1037 (by decide +kernel)) (Block.ok.part holds14_11 0 3169 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_9 2135 1612) (Block.part data14_10 0 2709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 2135 1612 (by decide +kernel)) (Block.ok.part holds14_10 0 2709 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 1554 2192) (Block.part data14_9 0 2135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 1554 2192 (by decide +kernel)) (Block.ok.part holds14_9 0 2135 (by decide +kernel)))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 813 2934) (Block.part data14_8 0 1554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 813 2934 (by decide +kernel)) (Block.ok.part holds14_8 0 1554 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 40 3706) (Block.part data14_7 0 813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 40 3706 (by decide +kernel)) (Block.ok.part holds14_7 0 813 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 3080 666) (Block.add data14_5 (Block.part data14_6 0 40)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 3080 666 (by decide +kernel)) (Block.ok.add holds14_5 (Block.ok.part holds14_6 0 40 (by decide +kernel))))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 2297 1450) (Block.part data14_4 0 3080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 2297 1450 (by decide +kernel)) (Block.ok.part holds14_4 0 3080 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1565 2181) (Block.part data14_3 0 2297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1565 2181 (by decide +kernel)) (Block.ok.part holds14_3 0 2297 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 778 2969) (Block.part data14_2 0 1565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 778 2969 (by decide +kernel)) (Block.ok.part holds14_2 0 1565 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 778 (by decide +kernel)))

theorem holds12_9 : Block.ok 16 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_9 3400 302) data13_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 3400 302 (by decide +kernel)) holds13_10)

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_8 3092 609) (Block.part data13_9 0 3400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 3092 609 (by decide +kernel)) (Block.ok.part holds13_9 0 3400 (by decide +kernel)))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_7 2834 868) (Block.part data13_8 0 3092))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 2834 868 (by decide +kernel)) (Block.ok.part holds13_8 0 3092 (by decide +kernel)))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_6 2496 1205) (Block.part data13_7 0 2834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 2496 1205 (by decide +kernel)) (Block.ok.part holds13_7 0 2834 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 2183 1519) (Block.part data13_6 0 2496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 2183 1519 (by decide +kernel)) (Block.ok.part holds13_6 0 2496 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 1829 1872) (Block.part data13_5 0 2183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 1829 1872 (by decide +kernel)) (Block.ok.part holds13_5 0 2183 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 1428 2274) (Block.part data13_4 0 1829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 1428 2274 (by decide +kernel)) (Block.ok.part holds13_4 0 1829 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 998 2703) (Block.part data13_3 0 1428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 998 2703 (by decide +kernel)) (Block.ok.part holds13_3 0 1428 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 537 3165) (Block.part data13_2 0 998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 537 3165 (by decide +kernel)) (Block.ok.part holds13_2 0 998 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 537 (by decide +kernel)))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.part data12_9 291 3567)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_9 291 3567 (by decide +kernel))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_8 508 3349) (Block.part data12_9 0 291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 508 3349 (by decide +kernel)) (Block.ok.part holds12_9 0 291 (by decide +kernel)))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_7 809 3048) (Block.part data12_8 0 508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 809 3048 (by decide +kernel)) (Block.ok.part holds12_8 0 508 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 947 2911) (Block.part data12_7 0 809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 947 2911 (by decide +kernel)) (Block.ok.part holds12_7 0 809 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 872 2985) (Block.part data12_6 0 947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 872 2985 (by decide +kernel)) (Block.ok.part holds12_6 0 947 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 801 3056) (Block.part data12_5 0 872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 801 3056 (by decide +kernel)) (Block.ok.part holds12_5 0 872 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 627 3231) (Block.part data12_4 0 801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 627 3231 (by decide +kernel)) (Block.ok.part holds12_4 0 801 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 454 3403) (Block.part data12_3 0 627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 454 3403 (by decide +kernel)) (Block.ok.part holds12_3 0 627 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 297 3560) (Block.part data12_2 0 454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 297 3560 (by decide +kernel)) (Block.ok.part holds12_2 0 454 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 297 (by decide +kernel)))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_8 3497 319) data11_9)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 3497 319 (by decide +kernel)) holds11_9)

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_7 3119 697) (Block.part data11_8 0 3497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 3119 697 (by decide +kernel)) (Block.ok.part holds11_8 0 3497 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_6 2732 1084) (Block.part data11_7 0 3119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 2732 1084 (by decide +kernel)) (Block.ok.part holds11_7 0 3119 (by decide +kernel)))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_5 2283 1533) (Block.part data11_6 0 2732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 2283 1533 (by decide +kernel)) (Block.ok.part holds11_6 0 2732 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_4 1851 1966) (Block.part data11_5 0 2283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 1851 1966 (by decide +kernel)) (Block.ok.part holds11_5 0 2283 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_3 1500 2316) (Block.part data11_4 0 1851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 1500 2316 (by decide +kernel)) (Block.ok.part holds11_4 0 1851 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_2 984 2832) (Block.part data11_3 0 1500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 984 2832 (by decide +kernel)) (Block.ok.part holds11_3 0 1500 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_1 480 3336) (Block.part data11_2 0 984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 480 3336 (by decide +kernel)) (Block.ok.part holds11_2 0 984 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 480 (by decide +kernel)))
