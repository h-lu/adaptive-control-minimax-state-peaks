module

public import PeakReview.Proofs.Edge20S008.Part00055

/-! Terminal root 20. The kernel checks every transition on 164,952 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 1350 2661) (Block.part data15_3 0 2147))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 1350 2661 (by decide +kernel)) (Block.ok.part holds15_3 0 2147 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 682 3329) (Block.part data15_2 0 1350))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 682 3329 (by decide +kernel)) (Block.ok.part holds15_2 0 1350 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 682))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 682 (by decide +kernel)))

theorem holds13_22 : Block.ok 20 data13_22 :=
  Block.pass (b := (Block.add (Block.part data14_27 2741 1244) data14_28)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_27 2741 1244 (by decide +kernel)) holds14_28)

theorem holds13_21 : Block.ok 20 data13_21 :=
  Block.pass (b := (Block.add (Block.part data14_26 1560 2426) (Block.part data14_27 0 2741))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_26 1560 2426 (by decide +kernel)) (Block.ok.part holds14_27 0 2741 (by decide +kernel)))

theorem holds13_20 : Block.ok 20 data13_20 :=
  Block.pass (b := (Block.add (Block.part data14_25 355 3630) (Block.part data14_26 0 1560))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_25 355 3630 (by decide +kernel)) (Block.ok.part holds14_26 0 1560 (by decide +kernel)))

theorem holds13_19 : Block.ok 20 data13_19 :=
  Block.pass (b := (Block.add (Block.part data14_23 3201 784) (Block.add data14_24 (Block.part data14_25 0 355)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_23 3201 784 (by decide +kernel)) (Block.ok.add holds14_24 (Block.ok.part holds14_25 0 355 (by decide +kernel))))

theorem holds13_18 : Block.ok 20 data13_18 :=
  Block.pass (b := (Block.add (Block.part data14_22 2047 1939) (Block.part data14_23 0 3201))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_22 2047 1939 (by decide +kernel)) (Block.ok.part holds14_23 0 3201 (by decide +kernel)))

theorem holds13_17 : Block.ok 20 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_21 904 3081) (Block.part data14_22 0 2047))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 904 3081 (by decide +kernel)) (Block.ok.part holds14_22 0 2047 (by decide +kernel)))

theorem holds13_16 : Block.ok 20 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_19 3678 307) (Block.add data14_20 (Block.part data14_21 0 904)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 3678 307 (by decide +kernel)) (Block.ok.add holds14_20 (Block.ok.part holds14_21 0 904 (by decide +kernel))))

theorem holds13_15 : Block.ok 20 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_18 2523 1462) (Block.part data14_19 0 3678))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 2523 1462 (by decide +kernel)) (Block.ok.part holds14_19 0 3678 (by decide +kernel)))

theorem holds13_14 : Block.ok 20 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_17 1554 2432) (Block.part data14_18 0 2523))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 1554 2432 (by decide +kernel)) (Block.ok.part holds14_18 0 2523 (by decide +kernel)))

theorem holds13_13 : Block.ok 20 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_16 555 3430) (Block.part data14_17 0 1554))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 555 3430 (by decide +kernel)) (Block.ok.part holds14_17 0 1554 (by decide +kernel)))

theorem holds13_12 : Block.ok 20 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_14 3432 553) (Block.add data14_15 (Block.part data14_16 0 555)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 3432 553 (by decide +kernel)) (Block.ok.add holds14_15 (Block.ok.part holds14_16 0 555 (by decide +kernel))))

theorem holds13_11 : Block.ok 20 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_13 2416 1570) (Block.part data14_14 0 3432))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 2416 1570 (by decide +kernel)) (Block.ok.part holds14_14 0 3432 (by decide +kernel)))

theorem holds13_10 : Block.ok 20 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_12 1400 2585) (Block.part data14_13 0 2416))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 1400 2585 (by decide +kernel)) (Block.ok.part holds14_13 0 2416 (by decide +kernel)))

theorem holds13_9 : Block.ok 20 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_11 333 3653) (Block.part data14_12 0 1400))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 333 3653 (by decide +kernel)) (Block.ok.part holds14_12 0 1400 (by decide +kernel)))

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_9 3312 673) (Block.add data14_10 (Block.part data14_11 0 333)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 3312 673 (by decide +kernel)) (Block.ok.add holds14_10 (Block.ok.part holds14_11 0 333 (by decide +kernel))))

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 2334 1652) (Block.part data14_9 0 3312))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 2334 1652 (by decide +kernel)) (Block.ok.part holds14_9 0 3312 (by decide +kernel)))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 1370 2615) (Block.part data14_8 0 2334))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 1370 2615 (by decide +kernel)) (Block.ok.part holds14_8 0 2334 (by decide +kernel)))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 339 3647) (Block.part data14_7 0 1370))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 339 3647 (by decide +kernel)) (Block.ok.part holds14_7 0 1370 (by decide +kernel)))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 3390 596) (Block.add data14_5 (Block.part data14_6 0 339)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 3390 596 (by decide +kernel)) (Block.ok.add holds14_5 (Block.ok.part holds14_6 0 339 (by decide +kernel))))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 2427 1558) (Block.part data14_4 0 3390))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 2427 1558 (by decide +kernel)) (Block.ok.part holds14_4 0 3390 (by decide +kernel)))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1522 2464) (Block.part data14_3 0 2427))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1522 2464 (by decide +kernel)) (Block.ok.part holds14_3 0 2427 (by decide +kernel)))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 651 3334) (Block.part data14_2 0 1522))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 651 3334 (by decide +kernel)) (Block.ok.part holds14_2 0 1522 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 651))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 651 (by decide +kernel)))

theorem holds12_17 : Block.ok 20 data12_17 :=
  Block.pass (b := (Block.add (Block.part data13_21 2519 1373) data13_22)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_21 2519 1373 (by decide +kernel)) holds13_22)

theorem holds12_16 : Block.ok 20 data12_16 :=
  Block.pass (b := (Block.add (Block.part data13_20 1224 2669) (Block.part data13_21 0 2519))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_20 1224 2669 (by decide +kernel)) (Block.ok.part holds13_21 0 2519 (by decide +kernel)))

theorem holds12_15 : Block.ok 20 data12_15 :=
  Block.pass (b := (Block.add (Block.part data13_18 3857 36) (Block.add data13_19 (Block.part data13_20 0 1224)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_18 3857 36 (by decide +kernel)) (Block.ok.add holds13_19 (Block.ok.part holds13_20 0 1224 (by decide +kernel))))

theorem holds12_14 : Block.ok 20 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_17 2775 1117) (Block.part data13_18 0 3857))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_17 2775 1117 (by decide +kernel)) (Block.ok.part holds13_18 0 3857 (by decide +kernel)))

theorem holds12_13 : Block.ok 20 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_16 1665 2228) (Block.part data13_17 0 2775))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 1665 2228 (by decide +kernel)) (Block.ok.part holds13_17 0 2775 (by decide +kernel)))

theorem holds12_12 : Block.ok 20 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_15 465 3427) (Block.part data13_16 0 1665))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 465 3427 (by decide +kernel)) (Block.ok.part holds13_16 0 1665 (by decide +kernel)))

theorem holds12_11 : Block.ok 20 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_13 3295 597) (Block.add data13_14 (Block.part data13_15 0 465)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 3295 597 (by decide +kernel)) (Block.ok.add holds13_14 (Block.ok.part holds13_15 0 465 (by decide +kernel))))

theorem holds12_10 : Block.ok 20 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_12 2183 1710) (Block.part data13_13 0 3295))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 2183 1710 (by decide +kernel)) (Block.ok.part holds13_13 0 3295 (by decide +kernel)))

theorem holds12_9 : Block.ok 20 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_11 1001 2891) (Block.part data13_12 0 2183))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 1001 2891 (by decide +kernel)) (Block.ok.part holds13_12 0 2183 (by decide +kernel)))

theorem holds12_8 : Block.ok 20 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_9 3815 77) (Block.add data13_10 (Block.part data13_11 0 1001)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 3815 77 (by decide +kernel)) (Block.ok.add holds13_10 (Block.ok.part holds13_11 0 1001 (by decide +kernel))))

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 2861 1032) (Block.part data13_9 0 3815))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 2861 1032 (by decide +kernel)) (Block.ok.part holds13_9 0 3815 (by decide +kernel)))

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 1911 1981) (Block.part data13_8 0 2861))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 1911 1981 (by decide +kernel)) (Block.ok.part holds13_8 0 2861 (by decide +kernel)))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_6 829 3064) (Block.part data13_7 0 1911))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 829 3064 (by decide +kernel)) (Block.ok.part holds13_7 0 1911 (by decide +kernel)))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 3713 180) (Block.add data13_5 (Block.part data13_6 0 829)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 3713 180 (by decide +kernel)) (Block.ok.add holds13_5 (Block.ok.part holds13_6 0 829 (by decide +kernel))))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2590 1302) (Block.part data13_4 0 3713))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2590 1302 (by decide +kernel)) (Block.ok.part holds13_4 0 3713 (by decide +kernel)))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1573 2320) (Block.part data13_3 0 2590))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1573 2320 (by decide +kernel)) (Block.ok.part holds13_3 0 2590 (by decide +kernel)))
