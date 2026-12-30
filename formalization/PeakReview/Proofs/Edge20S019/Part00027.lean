module

public import PeakReview.Proofs.Edge20S019.Part00020

/-! Terminal root 20. The kernel checks every transition on 162,043 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S019
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_2 2856 1072) (Block.part data12_3 0 2291))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 2856 1072 (by decide +kernel)) (Block.ok.part holds12_3 0 2291 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_1 3353 576) (Block.part data12_2 0 2856))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 3353 576 (by decide +kernel)) (Block.ok.part holds12_2 0 2856 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 3719 209) (Block.part data12_1 0 3353))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 3719 209 (by decide +kernel)) (Block.ok.part holds12_1 0 3353 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 3719)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 3719 (by decide +kernel))

theorem holds10_9 : Block.ok 20 data10_9 :=
  Block.pass (b := (Block.part data11_8 358 3375)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_8 358 3375 (by decide +kernel))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_7 756 2977) (Block.part data11_8 0 358))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 756 2977 (by decide +kernel)) (Block.ok.part holds11_8 0 358 (by decide +kernel)))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_6 1123 2609) (Block.part data11_7 0 756))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 1123 2609 (by decide +kernel)) (Block.ok.part holds11_7 0 756 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_5 1411 2322) (Block.part data11_6 0 1123))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 1411 2322 (by decide +kernel)) (Block.ok.part holds11_6 0 1123 (by decide +kernel)))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_4 1775 1958) (Block.part data11_5 0 1411))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 1775 1958 (by decide +kernel)) (Block.ok.part holds11_5 0 1411 (by decide +kernel)))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_3 2245 1487) (Block.part data11_4 0 1775))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 2245 1487 (by decide +kernel)) (Block.ok.part holds11_4 0 1775 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_2 2651 1082) (Block.part data11_3 0 2245))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 2651 1082 (by decide +kernel)) (Block.ok.part holds11_3 0 2245 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 2961 772) (Block.part data11_2 0 2651))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2961 772 (by decide +kernel)) (Block.ok.part holds11_2 0 2651 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 3336 396) (Block.part data11_1 0 2961))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3336 396 (by decide +kernel)) (Block.ok.part holds11_1 0 2961 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 3336)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 3336 (by decide +kernel))

theorem holds9_9 : Block.ok 20 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_8 3661 134) data10_9)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 3661 134 (by decide +kernel)) holds10_9)

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_7 3484 311) (Block.part data10_8 0 3661))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3484 311 (by decide +kernel)) (Block.ok.part holds10_8 0 3661 (by decide +kernel)))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_6 3362 434) (Block.part data10_7 0 3484))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3362 434 (by decide +kernel)) (Block.ok.part holds10_7 0 3484 (by decide +kernel)))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_5 3274 521) (Block.part data10_6 0 3362))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 3274 521 (by decide +kernel)) (Block.ok.part holds10_6 0 3362 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_4 3324 471) (Block.part data10_5 0 3274))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 3324 471 (by decide +kernel)) (Block.ok.part holds10_5 0 3274 (by decide +kernel)))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_3 3363 433) (Block.part data10_4 0 3324))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3363 433 (by decide +kernel)) (Block.ok.part holds10_4 0 3324 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_2 3409 386) (Block.part data10_3 0 3363))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3409 386 (by decide +kernel)) (Block.ok.part holds10_3 0 3363 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 3530 265) (Block.part data10_2 0 3409))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3530 265 (by decide +kernel)) (Block.ok.part holds10_2 0 3409 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 3619 176) (Block.part data10_1 0 3530))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3619 176 (by decide +kernel)) (Block.ok.part holds10_1 0 3530 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 3619)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 3619 (by decide +kernel))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_8 2716 1023) data9_9)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 2716 1023 (by decide +kernel)) holds9_9)

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_7 1794 1946) (Block.part data9_8 0 2716))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 1794 1946 (by decide +kernel)) (Block.ok.part holds9_8 0 2716 (by decide +kernel)))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_6 759 2980) (Block.part data9_7 0 1794))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 759 2980 (by decide +kernel)) (Block.ok.part holds9_7 0 1794 (by decide +kernel)))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_4 3419 321) (Block.add data9_5 (Block.part data9_6 0 759)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3419 321 (by decide +kernel)) (Block.ok.add holds9_5 (Block.ok.part holds9_6 0 759 (by decide +kernel))))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 2301 1438) (Block.part data9_4 0 3419))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2301 1438 (by decide +kernel)) (Block.ok.part holds9_4 0 3419 (by decide +kernel)))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 1478 2262) (Block.part data9_3 0 2301))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1478 2262 (by decide +kernel)) (Block.ok.part holds9_3 0 2301 (by decide +kernel)))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 687 3052) (Block.part data9_2 0 1478))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 687 3052 (by decide +kernel)) (Block.ok.part holds9_2 0 1478 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 687))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 687 (by decide +kernel)))

theorem holds7_5 : Block.ok 20 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_6 2670 1286) data8_7)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2670 1286 (by decide +kernel)) holds8_7)

theorem holds7_4 : Block.ok 20 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_5 1291 2665) (Block.part data8_6 0 2670))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 1291 2665 (by decide +kernel)) (Block.ok.part holds8_6 0 2670 (by decide +kernel)))

theorem holds7_3 : Block.ok 20 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_4 29 3927) (Block.part data8_5 0 1291))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 29 3927 (by decide +kernel)) (Block.ok.part holds8_5 0 1291 (by decide +kernel)))

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 2711 1245) (Block.add data8_3 (Block.part data8_4 0 29)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2711 1245 (by decide +kernel)) (Block.ok.add holds8_3 (Block.ok.part holds8_4 0 29 (by decide +kernel))))

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 1393 2563) (Block.part data8_2 0 2711))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1393 2563 (by decide +kernel)) (Block.ok.part holds8_2 0 2711 (by decide +kernel)))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 1393))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 1393 (by decide +kernel)))

theorem holds6_4 : Block.ok 20 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 3238 727) data7_5)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3238 727 (by decide +kernel)) holds7_5)

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 2473 1491) (Block.part data7_4 0 3238))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 2473 1491 (by decide +kernel)) (Block.ok.part holds7_4 0 3238 (by decide +kernel)))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 1619 2346) (Block.part data7_3 0 2473))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1619 2346 (by decide +kernel)) (Block.ok.part holds7_3 0 2473 (by decide +kernel)))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 808 3157) (Block.part data7_2 0 1619))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 808 3157 (by decide +kernel)) (Block.ok.part holds7_2 0 1619 (by decide +kernel)))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 808))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 808 (by decide +kernel)))
