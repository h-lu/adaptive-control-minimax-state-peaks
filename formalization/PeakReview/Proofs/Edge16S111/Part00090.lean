module

public import PeakReview.Proofs.Edge16S111.Part00083

/-! Terminal root 16. The kernel checks every transition on 158,968 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S111
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 644 3155) (Block.part data14_2 0 1165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 644 3155 (by decide +kernel)) (Block.ok.part holds14_2 0 1165 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 644 (by decide +kernel)))

theorem holds12_10 : Block.ok 16 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_10 3622 112) data13_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 3622 112 (by decide +kernel)) holds13_11)

theorem holds12_9 : Block.ok 16 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_9 3561 173) (Block.part data13_10 0 3622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 3561 173 (by decide +kernel)) (Block.ok.part holds13_10 0 3622 (by decide +kernel)))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_8 3534 200) (Block.part data13_9 0 3561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 3534 200 (by decide +kernel)) (Block.ok.part holds13_9 0 3561 (by decide +kernel)))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_7 3360 374) (Block.part data13_8 0 3534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 3360 374 (by decide +kernel)) (Block.ok.part holds13_8 0 3534 (by decide +kernel)))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_6 3239 494) (Block.part data13_7 0 3360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 3239 494 (by decide +kernel)) (Block.ok.part holds13_7 0 3360 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 3005 729) (Block.part data13_6 0 3239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 3005 729 (by decide +kernel)) (Block.ok.part holds13_6 0 3239 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 2703 1031) (Block.part data13_5 0 3005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 2703 1031 (by decide +kernel)) (Block.ok.part holds13_5 0 3005 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2236 1498) (Block.part data13_4 0 2703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2236 1498 (by decide +kernel)) (Block.ok.part holds13_4 0 2703 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1599 2135) (Block.part data13_3 0 2236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1599 2135 (by decide +kernel)) (Block.ok.part holds13_3 0 2236 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 840 2894) (Block.part data13_2 0 1599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 840 2894 (by decide +kernel)) (Block.ok.part holds13_2 0 1599 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 840 (by decide +kernel)))

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.part data12_10 303 3557)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_10 303 3557 (by decide +kernel))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_9 579 3281) (Block.part data12_10 0 303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 579 3281 (by decide +kernel)) (Block.ok.part holds12_10 0 303 (by decide +kernel)))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_8 862 2998) (Block.part data12_9 0 579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 862 2998 (by decide +kernel)) (Block.ok.part holds12_9 0 579 (by decide +kernel)))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_7 933 2927) (Block.part data12_8 0 862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 933 2927 (by decide +kernel)) (Block.ok.part holds12_8 0 862 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 936 2924) (Block.part data12_7 0 933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 936 2924 (by decide +kernel)) (Block.ok.part holds12_7 0 933 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 891 2969) (Block.part data12_6 0 936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 891 2969 (by decide +kernel)) (Block.ok.part holds12_6 0 936 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 843 3017) (Block.part data12_5 0 891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 843 3017 (by decide +kernel)) (Block.ok.part holds12_5 0 891 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 641 3219) (Block.part data12_4 0 843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 641 3219 (by decide +kernel)) (Block.ok.part holds12_4 0 843 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 460 3400) (Block.part data12_3 0 641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 460 3400 (by decide +kernel)) (Block.ok.part holds12_3 0 641 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 233 3627) (Block.part data12_2 0 460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 233 3627 (by decide +kernel)) (Block.ok.part holds12_2 0 460 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 233))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 233 (by decide +kernel)))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_9 3245 435) data11_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 3245 435 (by decide +kernel)) holds11_10)

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_8 2609 1071) (Block.part data11_9 0 3245))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 2609 1071 (by decide +kernel)) (Block.ok.part holds11_9 0 3245 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_7 1814 1866) (Block.part data11_8 0 2609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 1814 1866 (by decide +kernel)) (Block.ok.part holds11_8 0 2609 (by decide +kernel)))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_6 1048 2632) (Block.part data11_7 0 1814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 1048 2632 (by decide +kernel)) (Block.ok.part holds11_7 0 1814 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_5 125 3555) (Block.part data11_6 0 1048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 125 3555 (by decide +kernel)) (Block.ok.part holds11_6 0 1048 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_3 2944 736) (Block.add data11_4 (Block.part data11_5 0 125)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 2944 736 (by decide +kernel)) (Block.ok.add holds11_4 (Block.ok.part holds11_5 0 125 (by decide +kernel))))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_2 1978 1702) (Block.part data11_3 0 2944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 1978 1702 (by decide +kernel)) (Block.ok.part holds11_3 0 2944 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_1 1072 2608) (Block.part data11_2 0 1978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 1072 2608 (by decide +kernel)) (Block.ok.part holds11_2 0 1978 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 1072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 1072 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_7 2066 1579) data10_8)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 2066 1579 (by decide +kernel)) holds10_8)

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_6 395 3250) (Block.part data10_7 0 2066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 395 3250 (by decide +kernel)) (Block.ok.part holds10_7 0 2066 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_4 2217 1428) (Block.add data10_5 (Block.part data10_6 0 395)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2217 1428 (by decide +kernel)) (Block.ok.add holds10_5 (Block.ok.part holds10_6 0 395 (by decide +kernel))))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_3 475 3170) (Block.part data10_4 0 2217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 475 3170 (by decide +kernel)) (Block.ok.part holds10_4 0 2217 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 2120 1525) (Block.add data10_2 (Block.part data10_3 0 475)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2120 1525 (by decide +kernel)) (Block.ok.add holds10_2 (Block.ok.part holds10_3 0 475 (by decide +kernel))))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 2120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 2120 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_4 2269 1679) data9_5)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2269 1679 (by decide +kernel)) holds9_5)

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_3 357 3591) (Block.part data9_4 0 2269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 357 3591 (by decide +kernel)) (Block.ok.part holds9_4 0 2269 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 2310 1638) (Block.add data9_2 (Block.part data9_3 0 357)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2310 1638 (by decide +kernel)) (Block.ok.add holds9_2 (Block.ok.part holds9_3 0 357 (by decide +kernel))))
