module

public import PeakReview.Proofs.Edge20S005.Part00041

/-! Terminal root 20. The kernel checks every transition on 166,321 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds12_15 : Block.ok 20 data12_15 :=
  Block.pass (b := (Block.add (Block.part data13_16 2817 1134) (Block.part data13_17 0 3468))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 2817 1134 (by decide +kernel)) (Block.ok.part holds13_17 0 3468 (by decide +kernel)))

theorem holds12_14 : Block.ok 20 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_15 2174 1777) (Block.part data13_16 0 2817))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 2174 1777 (by decide +kernel)) (Block.ok.part holds13_16 0 2817 (by decide +kernel)))

theorem holds12_13 : Block.ok 20 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_14 1651 2300) (Block.part data13_15 0 2174))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 1651 2300 (by decide +kernel)) (Block.ok.part holds13_15 0 2174 (by decide +kernel)))

theorem holds12_12 : Block.ok 20 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_13 1206 2745) (Block.part data13_14 0 1651))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 1206 2745 (by decide +kernel)) (Block.ok.part holds13_14 0 1651 (by decide +kernel)))

theorem holds12_11 : Block.ok 20 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_12 737 3214) (Block.part data13_13 0 1206))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 737 3214 (by decide +kernel)) (Block.ok.part holds13_13 0 1206 (by decide +kernel)))

theorem holds12_10 : Block.ok 20 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_11 355 3596) (Block.part data13_12 0 737))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 355 3596 (by decide +kernel)) (Block.ok.part holds13_12 0 737 (by decide +kernel)))

theorem holds12_9 : Block.ok 20 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_10 30 3921) (Block.part data13_11 0 355))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 30 3921 (by decide +kernel)) (Block.ok.part holds13_11 0 355 (by decide +kernel)))

theorem holds12_8 : Block.ok 20 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_8 3489 462) (Block.add data13_9 (Block.part data13_10 0 30)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 3489 462 (by decide +kernel)) (Block.ok.add holds13_9 (Block.ok.part holds13_10 0 30 (by decide +kernel))))

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_7 2939 1012) (Block.part data13_8 0 3489))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 2939 1012 (by decide +kernel)) (Block.ok.part holds13_8 0 3489 (by decide +kernel)))

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_6 2235 1716) (Block.part data13_7 0 2939))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 2235 1716 (by decide +kernel)) (Block.ok.part holds13_7 0 2939 (by decide +kernel)))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 1678 2273) (Block.part data13_6 0 2235))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 1678 2273 (by decide +kernel)) (Block.ok.part holds13_6 0 2235 (by decide +kernel)))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 1257 2694) (Block.part data13_5 0 1678))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 1257 2694 (by decide +kernel)) (Block.ok.part holds13_5 0 1678 (by decide +kernel)))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 936 3015) (Block.part data13_4 0 1257))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 936 3015 (by decide +kernel)) (Block.ok.part holds13_4 0 1257 (by decide +kernel)))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 706 3245) (Block.part data13_3 0 936))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 706 3245 (by decide +kernel)) (Block.ok.part holds13_3 0 936 (by decide +kernel)))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 368 3583) (Block.part data13_2 0 706))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 368 3583 (by decide +kernel)) (Block.ok.part holds13_2 0 706 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 368))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 368 (by decide +kernel)))

theorem holds11_15 : Block.ok 20 data11_15 :=
  Block.pass (b := (Block.add (Block.part data12_15 3753 139) data12_16)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_15 3753 139 (by decide +kernel)) holds12_16)

theorem holds11_14 : Block.ok 20 data11_14 :=
  Block.pass (b := (Block.add (Block.part data12_14 3614 278) (Block.part data12_15 0 3753))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_14 3614 278 (by decide +kernel)) (Block.ok.part holds12_15 0 3753 (by decide +kernel)))

theorem holds11_13 : Block.ok 20 data11_13 :=
  Block.pass (b := (Block.add (Block.part data12_13 3445 447) (Block.part data12_14 0 3614))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 3445 447 (by decide +kernel)) (Block.ok.part holds12_14 0 3614 (by decide +kernel)))

theorem holds11_12 : Block.ok 20 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_12 3043 849) (Block.part data12_13 0 3445))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 3043 849 (by decide +kernel)) (Block.ok.part holds12_13 0 3445 (by decide +kernel)))

theorem holds11_11 : Block.ok 20 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_11 2613 1279) (Block.part data12_12 0 3043))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 2613 1279 (by decide +kernel)) (Block.ok.part holds12_12 0 3043 (by decide +kernel)))

theorem holds11_10 : Block.ok 20 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_10 2246 1646) (Block.part data12_11 0 2613))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 2246 1646 (by decide +kernel)) (Block.ok.part holds12_11 0 2613 (by decide +kernel)))

theorem holds11_9 : Block.ok 20 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_9 2139 1753) (Block.part data12_10 0 2246))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 2139 1753 (by decide +kernel)) (Block.ok.part holds12_10 0 2246 (by decide +kernel)))

theorem holds11_8 : Block.ok 20 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_8 1936 1955) (Block.part data12_9 0 2139))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 1936 1955 (by decide +kernel)) (Block.ok.part holds12_9 0 2139 (by decide +kernel)))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_7 1753 2139) (Block.part data12_8 0 1936))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 1753 2139 (by decide +kernel)) (Block.ok.part holds12_8 0 1936 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 1515 2377) (Block.part data12_7 0 1753))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 1515 2377 (by decide +kernel)) (Block.ok.part holds12_7 0 1753 (by decide +kernel)))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 1265 2627) (Block.part data12_6 0 1515))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 1265 2627 (by decide +kernel)) (Block.ok.part holds12_6 0 1515 (by decide +kernel)))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 1036 2856) (Block.part data12_5 0 1265))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 1036 2856 (by decide +kernel)) (Block.ok.part holds12_5 0 1265 (by decide +kernel)))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 802 3090) (Block.part data12_4 0 1036))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 802 3090 (by decide +kernel)) (Block.ok.part holds12_4 0 1036 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 599 3293) (Block.part data12_3 0 802))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 599 3293 (by decide +kernel)) (Block.ok.part holds12_3 0 802 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 275 3617) (Block.part data12_2 0 599))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 275 3617 (by decide +kernel)) (Block.ok.part holds12_2 0 599 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 275))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 275 (by decide +kernel)))

theorem holds10_16 : Block.ok 20 data10_16 :=
  Block.pass (b := (Block.part data11_15 467 3563)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_15 467 3563 (by decide +kernel))

theorem holds10_15 : Block.ok 20 data10_15 :=
  Block.pass (b := (Block.add (Block.part data11_14 1013 3016) (Block.part data11_15 0 467))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_14 1013 3016 (by decide +kernel)) (Block.ok.part holds11_15 0 467 (by decide +kernel)))

theorem holds10_14 : Block.ok 20 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_13 1539 2490) (Block.part data11_14 0 1013))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_13 1539 2490 (by decide +kernel)) (Block.ok.part holds11_14 0 1013 (by decide +kernel)))

theorem holds10_13 : Block.ok 20 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_12 1953 2076) (Block.part data11_13 0 1539))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 1953 2076 (by decide +kernel)) (Block.ok.part holds11_13 0 1539 (by decide +kernel)))

theorem holds10_12 : Block.ok 20 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_11 2262 1767) (Block.part data11_12 0 1953))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 2262 1767 (by decide +kernel)) (Block.ok.part holds11_12 0 1953 (by decide +kernel)))

theorem holds10_11 : Block.ok 20 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_10 2576 1453) (Block.part data11_11 0 2262))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 2576 1453 (by decide +kernel)) (Block.ok.part holds11_11 0 2262 (by decide +kernel)))

theorem holds10_10 : Block.ok 20 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_9 2932 1097) (Block.part data11_10 0 2576))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 2932 1097 (by decide +kernel)) (Block.ok.part holds11_10 0 2576 (by decide +kernel)))

theorem holds10_9 : Block.ok 20 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_8 3364 665) (Block.part data11_9 0 2932))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 3364 665 (by decide +kernel)) (Block.ok.part holds11_9 0 2932 (by decide +kernel)))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_7 3620 409) (Block.part data11_8 0 3364))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 3620 409 (by decide +kernel)) (Block.ok.part holds11_8 0 3364 (by decide +kernel)))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_6 3876 153) (Block.part data11_7 0 3620))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 3876 153 (by decide +kernel)) (Block.ok.part holds11_7 0 3620 (by decide +kernel)))
