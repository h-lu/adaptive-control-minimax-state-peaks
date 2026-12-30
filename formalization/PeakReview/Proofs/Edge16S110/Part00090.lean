module

public import PeakReview.Proofs.Edge16S110.Part00083

/-! Terminal root 16. The kernel checks every transition on 163,142 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds12_10 : Block.ok 16 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_11 2390 1609) (Block.part data13_12 0 2923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 2390 1609 (by decide +kernel)) (Block.ok.part holds13_12 0 2923 (by decide +kernel)))

theorem holds12_9 : Block.ok 16 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_10 1788 2211) (Block.part data13_11 0 2390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 1788 2211 (by decide +kernel)) (Block.ok.part holds13_11 0 2390 (by decide +kernel)))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_9 1012 2986) (Block.part data13_10 0 1788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 1012 2986 (by decide +kernel)) (Block.ok.part holds13_10 0 1788 (by decide +kernel)))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 352 3647) (Block.part data13_9 0 1012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 352 3647 (by decide +kernel)) (Block.ok.part holds13_9 0 1012 (by decide +kernel)))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_6 3692 307) (Block.add data13_7 (Block.part data13_8 0 352)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 3692 307 (by decide +kernel)) (Block.ok.add holds13_7 (Block.ok.part holds13_8 0 352 (by decide +kernel))))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 3196 803) (Block.part data13_6 0 3692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 3196 803 (by decide +kernel)) (Block.ok.part holds13_6 0 3692 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 2810 1188) (Block.part data13_5 0 3196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 2810 1188 (by decide +kernel)) (Block.ok.part holds13_5 0 3196 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2227 1772) (Block.part data13_4 0 2810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2227 1772 (by decide +kernel)) (Block.ok.part holds13_4 0 2810 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1641 2358) (Block.part data13_3 0 2227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1641 2358 (by decide +kernel)) (Block.ok.part holds13_3 0 2227 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 805 3194) (Block.part data13_2 0 1641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 805 3194 (by decide +kernel)) (Block.ok.part holds13_2 0 1641 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 805 (by decide +kernel)))

theorem holds11_13 : Block.ok 16 data11_13 :=
  Block.pass (b := (Block.add (Block.part data12_15 3158 718) data12_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_15 3158 718 (by decide +kernel)) holds12_16)

theorem holds11_12 : Block.ok 16 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_14 2235 1641) (Block.part data12_15 0 3158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_14 2235 1641 (by decide +kernel)) (Block.ok.part holds12_15 0 3158 (by decide +kernel)))

theorem holds11_11 : Block.ok 16 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_13 1253 2623) (Block.part data12_14 0 2235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 1253 2623 (by decide +kernel)) (Block.ok.part holds12_14 0 2235 (by decide +kernel)))

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_12 116 3760) (Block.part data12_13 0 1253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 116 3760 (by decide +kernel)) (Block.ok.part holds12_13 0 1253 (by decide +kernel)))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_10 2924 952) (Block.add data12_11 (Block.part data12_12 0 116)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 2924 952 (by decide +kernel)) (Block.ok.add holds12_11 (Block.ok.part holds12_12 0 116 (by decide +kernel))))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_9 1805 2071) (Block.part data12_10 0 2924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 1805 2071 (by decide +kernel)) (Block.ok.part holds12_10 0 2924 (by decide +kernel)))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_8 1016 2860) (Block.part data12_9 0 1805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 1016 2860 (by decide +kernel)) (Block.ok.part holds12_9 0 1805 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_7 298 3578) (Block.part data12_8 0 1016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 298 3578 (by decide +kernel)) (Block.ok.part holds12_8 0 1016 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 3625 250) (Block.add data12_6 (Block.part data12_7 0 298)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 3625 250 (by decide +kernel)) (Block.ok.add holds12_6 (Block.ok.part holds12_7 0 298 (by decide +kernel))))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 3136 740) (Block.part data12_5 0 3625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 3136 740 (by decide +kernel)) (Block.ok.part holds12_5 0 3625 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 2401 1475) (Block.part data12_4 0 3136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2401 1475 (by decide +kernel)) (Block.ok.part holds12_4 0 3136 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 1551 2325) (Block.part data12_3 0 2401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 1551 2325 (by decide +kernel)) (Block.ok.part holds12_3 0 2401 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 763 3113) (Block.part data12_2 0 1551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 763 3113 (by decide +kernel)) (Block.ok.part holds12_2 0 1551 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 763 (by decide +kernel)))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_12 3074 888) data11_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 3074 888 (by decide +kernel)) holds11_13)

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_11 2028 1933) (Block.part data11_12 0 3074))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 2028 1933 (by decide +kernel)) (Block.ok.part holds11_12 0 3074 (by decide +kernel)))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_10 883 3079) (Block.part data11_11 0 2028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 883 3079 (by decide +kernel)) (Block.ok.part holds11_11 0 2028 (by decide +kernel)))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_8 3701 260) (Block.add data11_9 (Block.part data11_10 0 883)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 3701 260 (by decide +kernel)) (Block.ok.add holds11_9 (Block.ok.part holds11_10 0 883 (by decide +kernel))))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_7 2592 1370) (Block.part data11_8 0 3701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 2592 1370 (by decide +kernel)) (Block.ok.part holds11_8 0 3701 (by decide +kernel)))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_6 1676 2286) (Block.part data11_7 0 2592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 1676 2286 (by decide +kernel)) (Block.ok.part holds11_7 0 2592 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_5 593 3368) (Block.part data11_6 0 1676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 593 3368 (by decide +kernel)) (Block.ok.part holds11_6 0 1676 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_3 3496 466) (Block.add data11_4 (Block.part data11_5 0 593)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3496 466 (by decide +kernel)) (Block.ok.add holds11_4 (Block.ok.part holds11_5 0 593 (by decide +kernel))))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_2 2378 1583) (Block.part data11_3 0 3496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 2378 1583 (by decide +kernel)) (Block.ok.part holds11_3 0 3496 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_1 1257 2705) (Block.part data11_2 0 2378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 1257 2705 (by decide +kernel)) (Block.ok.part holds11_2 0 2378 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 1257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 1257 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_9 1630 2115) data10_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 1630 2115 (by decide +kernel)) holds10_10)

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_7 3076 669) (Block.add data10_8 (Block.part data10_9 0 1630)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3076 669 (by decide +kernel)) (Block.ok.add holds10_8 (Block.ok.part holds10_9 0 1630 (by decide +kernel))))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_6 927 2818) (Block.part data10_7 0 3076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 927 2818 (by decide +kernel)) (Block.ok.part holds10_7 0 3076 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_4 2615 1130) (Block.add data10_5 (Block.part data10_6 0 927)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2615 1130 (by decide +kernel)) (Block.ok.add holds10_5 (Block.ok.part holds10_6 0 927 (by decide +kernel))))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_3 605 3140) (Block.part data10_4 0 2615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 605 3140 (by decide +kernel)) (Block.ok.part holds10_4 0 2615 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 2223 1522) (Block.add data10_2 (Block.part data10_3 0 605)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2223 1522 (by decide +kernel)) (Block.ok.add holds10_2 (Block.ok.part holds10_3 0 605 (by decide +kernel))))
