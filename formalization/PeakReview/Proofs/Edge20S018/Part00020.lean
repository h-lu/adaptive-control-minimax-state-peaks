module

public import PeakReview.Proofs.Edge20S018.Part00013

/-! Terminal root 20. The kernel checks every transition on 160,060 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S018
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 2428 1443) (Block.part data14_4 0 2980))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 2428 1443 (by decide +kernel)) (Block.ok.part holds14_4 0 2980 (by decide +kernel)))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1580 2291) (Block.part data14_3 0 2428))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1580 2291 (by decide +kernel)) (Block.ok.part holds14_3 0 2428 (by decide +kernel)))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 784 3087) (Block.part data14_2 0 1580))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 784 3087 (by decide +kernel)) (Block.ok.part holds14_2 0 1580 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 784))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 784 (by decide +kernel)))

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.part data13_6 233 3551)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_6 233 3551 (by decide +kernel))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 325 3459) (Block.part data13_6 0 233))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 325 3459 (by decide +kernel)) (Block.ok.part holds13_6 0 233 (by decide +kernel)))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 498 3286) (Block.part data13_5 0 325))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 498 3286 (by decide +kernel)) (Block.ok.part holds13_5 0 325 (by decide +kernel)))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 428 3356) (Block.part data13_4 0 498))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 428 3356 (by decide +kernel)) (Block.ok.part holds13_4 0 498 (by decide +kernel)))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 334 3450) (Block.part data13_3 0 428))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 334 3450 (by decide +kernel)) (Block.ok.part holds13_3 0 428 (by decide +kernel)))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 204 3580) (Block.part data13_2 0 334))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 204 3580 (by decide +kernel)) (Block.ok.part holds13_2 0 334 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 204))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 204 (by decide +kernel)))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.part data12_6 645 3108)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_6 645 3108 (by decide +kernel))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_5 1317 2436) (Block.part data12_6 0 645))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 1317 2436 (by decide +kernel)) (Block.ok.part holds12_6 0 645 (by decide +kernel)))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_4 1965 1787) (Block.part data12_5 0 1317))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 1965 1787 (by decide +kernel)) (Block.ok.part holds12_5 0 1317 (by decide +kernel)))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_3 2368 1385) (Block.part data12_4 0 1965))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2368 1385 (by decide +kernel)) (Block.ok.part holds12_4 0 1965 (by decide +kernel)))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_2 2770 982) (Block.part data12_3 0 2368))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 2770 982 (by decide +kernel)) (Block.ok.part holds12_3 0 2368 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_1 3047 706) (Block.part data12_2 0 2770))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 3047 706 (by decide +kernel)) (Block.ok.part holds12_2 0 2770 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 3327 425) (Block.part data12_1 0 3047))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 3327 425 (by decide +kernel)) (Block.ok.part holds12_1 0 3047 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 3327)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 3327 (by decide +kernel))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.part data11_7 428 3280)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_7 428 3280 (by decide +kernel))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_6 1036 2671) (Block.part data11_7 0 428))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 1036 2671 (by decide +kernel)) (Block.ok.part holds11_7 0 428 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_5 1762 1945) (Block.part data11_6 0 1036))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 1762 1945 (by decide +kernel)) (Block.ok.part holds11_6 0 1036 (by decide +kernel)))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_4 2383 1324) (Block.part data11_5 0 1762))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 2383 1324 (by decide +kernel)) (Block.ok.part holds11_5 0 1762 (by decide +kernel)))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_3 2776 931) (Block.part data11_4 0 2383))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 2776 931 (by decide +kernel)) (Block.ok.part holds11_4 0 2383 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_2 2851 856) (Block.part data11_3 0 2776))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 2851 856 (by decide +kernel)) (Block.ok.part holds11_3 0 2776 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 2967 740) (Block.part data11_2 0 2851))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2967 740 (by decide +kernel)) (Block.ok.part holds11_2 0 2851 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 3178 529) (Block.part data11_1 0 2967))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3178 529 (by decide +kernel)) (Block.ok.part holds11_1 0 2967 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 3178)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 3178 (by decide +kernel))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_7 3575 224) data10_8)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3575 224 (by decide +kernel)) holds10_8)

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_6 3502 296) (Block.part data10_7 0 3575))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3502 296 (by decide +kernel)) (Block.ok.part holds10_7 0 3575 (by decide +kernel)))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_5 3703 96) (Block.part data10_6 0 3502))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 3703 96 (by decide +kernel)) (Block.ok.part holds10_6 0 3502 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.part data10_5 94 3609)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 94 3609 (by decide +kernel))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_4 124 3674) (Block.part data10_5 0 94))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 124 3674 (by decide +kernel)) (Block.ok.part holds10_5 0 94 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 45 3754) (Block.part data10_4 0 124))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 45 3754 (by decide +kernel)) (Block.ok.part holds10_4 0 124 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 3765 34) (Block.add data10_2 (Block.part data10_3 0 45)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3765 34 (by decide +kernel)) (Block.ok.add holds10_2 (Block.ok.part holds10_3 0 45 (by decide +kernel))))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 3664 134) (Block.part data10_1 0 3765))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3664 134 (by decide +kernel)) (Block.ok.part holds10_1 0 3765 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 3664)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 3664 (by decide +kernel))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_7 3458 464) data9_8)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 3458 464 (by decide +kernel)) holds9_8)

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_6 3047 874) (Block.part data9_7 0 3458))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 3047 874 (by decide +kernel)) (Block.ok.part holds9_7 0 3458 (by decide +kernel)))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_5 2718 1204) (Block.part data9_6 0 3047))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2718 1204 (by decide +kernel)) (Block.ok.part holds9_6 0 3047 (by decide +kernel)))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_4 2246 1676) (Block.part data9_5 0 2718))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2246 1676 (by decide +kernel)) (Block.ok.part holds9_5 0 2718 (by decide +kernel)))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 1773 2148) (Block.part data9_4 0 2246))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1773 2148 (by decide +kernel)) (Block.ok.part holds9_4 0 2246 (by decide +kernel)))
