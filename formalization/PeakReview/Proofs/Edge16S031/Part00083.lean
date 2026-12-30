module

public import PeakReview.Proofs.Edge16S031.Part00076

/-! Terminal root 16. The kernel checks every transition on 161,520 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 2553 1377) (Block.add data16_6 (Block.part data16_7 0 204)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 2553 1377 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 204 (by decide +kernel))))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 1056 2874) (Block.part data16_5 0 2553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1056 2874 (by decide +kernel)) (Block.ok.part holds16_5 0 2553 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 3395 535) (Block.add data16_3 (Block.part data16_4 0 1056)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3395 535 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 1056 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1810 2120) (Block.part data16_2 0 3395))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1810 2120 (by decide +kernel)) (Block.ok.part holds16_2 0 3395 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1810 (by decide +kernel)))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_17 2184 1733) data15_18)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 2184 1733 (by decide +kernel)) holds15_18)

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_16 458 3458) (Block.part data15_17 0 2184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 458 3458 (by decide +kernel)) (Block.ok.part holds15_17 0 2184 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_14 2646 1271) (Block.add data15_15 (Block.part data15_16 0 458)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 2646 1271 (by decide +kernel)) (Block.ok.add holds15_15 (Block.ok.part holds15_16 0 458 (by decide +kernel))))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_13 970 2946) (Block.part data15_14 0 2646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 970 2946 (by decide +kernel)) (Block.ok.part holds15_14 0 2646 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_11 3129 788) (Block.add data15_12 (Block.part data15_13 0 970)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 3129 788 (by decide +kernel)) (Block.ok.add holds15_12 (Block.ok.part holds15_13 0 970 (by decide +kernel))))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_10 1371 2545) (Block.part data15_11 0 3129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 1371 2545 (by decide +kernel)) (Block.ok.part holds15_11 0 3129 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 3406 510) (Block.add data15_9 (Block.part data15_10 0 1371)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 3406 510 (by decide +kernel)) (Block.ok.add holds15_9 (Block.ok.part holds15_10 0 1371 (by decide +kernel))))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_7 1615 2302) (Block.part data15_8 0 3406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 1615 2302 (by decide +kernel)) (Block.ok.part holds15_8 0 3406 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 3803 113) (Block.add data15_6 (Block.part data15_7 0 1615)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 3803 113 (by decide +kernel)) (Block.ok.add holds15_6 (Block.ok.part holds15_7 0 1615 (by decide +kernel))))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 1961 1956) (Block.part data15_5 0 3803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 1961 1956 (by decide +kernel)) (Block.ok.part holds15_5 0 3803 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 3900 16) (Block.add data15_3 (Block.part data15_4 0 1961)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 3900 16 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 1961 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 2044 1873) (Block.part data15_2 0 3900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 2044 1873 (by decide +kernel)) (Block.ok.part holds15_2 0 3900 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 2044))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 2044 (by decide +kernel)))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_11 2988 944) data14_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 2988 944 (by decide +kernel)) holds14_12)

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 2010 1923) (Block.part data14_11 0 2988))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 2010 1923 (by decide +kernel)) (Block.ok.part holds14_11 0 2988 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 978 2954) (Block.part data14_10 0 2010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 978 2954 (by decide +kernel)) (Block.ok.part holds14_10 0 2010 (by decide +kernel)))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 3830 102) (Block.add data14_8 (Block.part data14_9 0 978)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 3830 102 (by decide +kernel)) (Block.ok.add holds14_8 (Block.ok.part holds14_9 0 978 (by decide +kernel))))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 2670 1263) (Block.part data14_7 0 3830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 2670 1263 (by decide +kernel)) (Block.ok.part holds14_7 0 3830 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 1341 2591) (Block.part data14_6 0 2670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 1341 2591 (by decide +kernel)) (Block.ok.part holds14_6 0 2670 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_4 94 3839) (Block.part data14_5 0 1341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 94 3839 (by decide +kernel)) (Block.ok.part holds14_5 0 1341 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2655 1278) (Block.add data14_3 (Block.part data14_4 0 94)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2655 1278 (by decide +kernel)) (Block.ok.add holds14_3 (Block.ok.part holds14_4 0 94 (by decide +kernel))))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1290 2642) (Block.part data14_2 0 2655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1290 2642 (by decide +kernel)) (Block.ok.part holds14_2 0 2655 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1290 (by decide +kernel)))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 2903 827) data13_9)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 2903 827 (by decide +kernel)) holds13_9)

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 1985 1745) (Block.part data13_8 0 2903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 1985 1745 (by decide +kernel)) (Block.ok.part holds13_8 0 2903 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_6 1055 2675) (Block.part data13_7 0 1985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 1055 2675 (by decide +kernel)) (Block.ok.part holds13_7 0 1985 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_5 216 3514) (Block.part data13_6 0 1055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 216 3514 (by decide +kernel)) (Block.ok.part holds13_6 0 1055 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 3011 719) (Block.add data13_4 (Block.part data13_5 0 216)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 3011 719 (by decide +kernel)) (Block.ok.add holds13_4 (Block.ok.part holds13_5 0 216 (by decide +kernel))))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 2081 1649) (Block.part data13_3 0 3011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 2081 1649 (by decide +kernel)) (Block.ok.part holds13_3 0 3011 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 1116 2614) (Block.part data13_2 0 2081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 1116 2614 (by decide +kernel)) (Block.ok.part holds13_2 0 2081 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 1116))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 1116 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.part data12_7 160 3554)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_7 160 3554 (by decide +kernel))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_6 77 3637) (Block.part data12_7 0 160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 77 3637 (by decide +kernel)) (Block.ok.part holds12_7 0 160 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 3461 253) (Block.add data12_5 (Block.part data12_6 0 77)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 3461 253 (by decide +kernel)) (Block.ok.add holds12_5 (Block.ok.part holds12_6 0 77 (by decide +kernel))))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 2830 884) (Block.part data12_4 0 3461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2830 884 (by decide +kernel)) (Block.ok.part holds12_4 0 3461 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 2062 1652) (Block.part data12_3 0 2830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 2062 1652 (by decide +kernel)) (Block.ok.part holds12_3 0 2830 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 1129 2585) (Block.part data12_2 0 2062))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 1129 2585 (by decide +kernel)) (Block.ok.part holds12_2 0 2062 (by decide +kernel)))
