module

public import PeakReview.Proofs.Edge16S072.Part00069

/-! Terminal root 16. The kernel checks every transition on 168,189 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_20 455 3504) (Block.part data16_21 0 2321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 455 3504 (by decide +kernel)) (Block.ok.part holds16_21 0 2321 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_18 2582 1376) (Block.add data16_19 (Block.part data16_20 0 455)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2582 1376 (by decide +kernel)) (Block.ok.add holds16_19 (Block.ok.part holds16_20 0 455 (by decide +kernel))))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_17 983 2976) (Block.part data16_18 0 2582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 983 2976 (by decide +kernel)) (Block.ok.part holds16_18 0 2582 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_15 3218 741) (Block.add data16_16 (Block.part data16_17 0 983)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3218 741 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 983 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_14 1573 2385) (Block.part data16_15 0 3218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 1573 2385 (by decide +kernel)) (Block.ok.part holds16_15 0 3218 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 3812 147) (Block.add data16_13 (Block.part data16_14 0 1573)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 3812 147 (by decide +kernel)) (Block.ok.add holds16_13 (Block.ok.part holds16_14 0 1573 (by decide +kernel))))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 2109 1850) (Block.part data16_12 0 3812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 2109 1850 (by decide +kernel)) (Block.ok.part holds16_12 0 3812 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_10 414 3544) (Block.part data16_11 0 2109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 414 3544 (by decide +kernel)) (Block.ok.part holds16_11 0 2109 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 2727 1232) (Block.add data16_9 (Block.part data16_10 0 414)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 2727 1232 (by decide +kernel)) (Block.ok.add holds16_9 (Block.ok.part holds16_10 0 414 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_7 966 2992) (Block.part data16_8 0 2727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 966 2992 (by decide +kernel)) (Block.ok.part holds16_8 0 2727 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 3221 738) (Block.add data16_6 (Block.part data16_7 0 966)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3221 738 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 966 (by decide +kernel))))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 1546 2413) (Block.part data16_5 0 3221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1546 2413 (by decide +kernel)) (Block.ok.part holds16_5 0 3221 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 3725 234) (Block.add data16_3 (Block.part data16_4 0 1546)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3725 234 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 1546 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1911 2048) (Block.part data16_2 0 3725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1911 2048 (by decide +kernel)) (Block.ok.part holds16_2 0 3725 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1911 (by decide +kernel)))

theorem holds14_23 : Block.ok 16 data14_23 :=
  Block.pass (b := (Block.add (Block.part data15_33 2329 1684) data15_34)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_33 2329 1684 (by decide +kernel)) holds15_34)

theorem holds14_22 : Block.ok 16 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_32 514 3499) (Block.part data15_33 0 2329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_32 514 3499 (by decide +kernel)) (Block.ok.part holds15_33 0 2329 (by decide +kernel)))

theorem holds14_21 : Block.ok 16 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_30 2670 1342) (Block.add data15_31 (Block.part data15_32 0 514)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_30 2670 1342 (by decide +kernel)) (Block.ok.add holds15_31 (Block.ok.part holds15_32 0 514 (by decide +kernel))))

theorem holds14_20 : Block.ok 16 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_29 774 3239) (Block.part data15_30 0 2670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_29 774 3239 (by decide +kernel)) (Block.ok.part holds15_30 0 2670 (by decide +kernel)))

theorem holds14_19 : Block.ok 16 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_27 2938 1075) (Block.add data15_28 (Block.part data15_29 0 774)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_27 2938 1075 (by decide +kernel)) (Block.ok.add holds15_28 (Block.ok.part holds15_29 0 774 (by decide +kernel))))

theorem holds14_18 : Block.ok 16 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_26 999 3014) (Block.part data15_27 0 2938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_26 999 3014 (by decide +kernel)) (Block.ok.part holds15_27 0 2938 (by decide +kernel)))

theorem holds14_17 : Block.ok 16 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_24 3088 925) (Block.add data15_25 (Block.part data15_26 0 999)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 3088 925 (by decide +kernel)) (Block.ok.add holds15_25 (Block.ok.part holds15_26 0 999 (by decide +kernel))))

theorem holds14_16 : Block.ok 16 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_23 1198 2815) (Block.part data15_24 0 3088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 1198 2815 (by decide +kernel)) (Block.ok.part holds15_24 0 3088 (by decide +kernel)))

theorem holds14_15 : Block.ok 16 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_21 3220 793) (Block.add data15_22 (Block.part data15_23 0 1198)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 3220 793 (by decide +kernel)) (Block.ok.add holds15_22 (Block.ok.part holds15_23 0 1198 (by decide +kernel))))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_20 1361 2651) (Block.part data15_21 0 3220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 1361 2651 (by decide +kernel)) (Block.ok.part holds15_21 0 3220 (by decide +kernel)))

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_18 3592 421) (Block.add data15_19 (Block.part data15_20 0 1361)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 3592 421 (by decide +kernel)) (Block.ok.add holds15_19 (Block.ok.part holds15_20 0 1361 (by decide +kernel))))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_17 1745 2268) (Block.part data15_18 0 3592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 1745 2268 (by decide +kernel)) (Block.ok.part holds15_18 0 3592 (by decide +kernel)))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_15 3911 101) (Block.add data15_16 (Block.part data15_17 0 1745)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 3911 101 (by decide +kernel)) (Block.ok.add holds15_16 (Block.ok.part holds15_17 0 1745 (by decide +kernel))))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_14 1954 2059) (Block.part data15_15 0 3911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 1954 2059 (by decide +kernel)) (Block.ok.part holds15_15 0 3911 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_13 121 3892) (Block.part data15_14 0 1954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 121 3892 (by decide +kernel)) (Block.ok.part holds15_14 0 1954 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_11 2471 1542) (Block.add data15_12 (Block.part data15_13 0 121)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 2471 1542 (by decide +kernel)) (Block.ok.add holds15_12 (Block.ok.part holds15_13 0 121 (by decide +kernel))))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_10 705 3307) (Block.part data15_11 0 2471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 705 3307 (by decide +kernel)) (Block.ok.part holds15_11 0 2471 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 2962 1051) (Block.add data15_9 (Block.part data15_10 0 705)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 2962 1051 (by decide +kernel)) (Block.ok.add holds15_9 (Block.ok.part holds15_10 0 705 (by decide +kernel))))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_7 1141 2872) (Block.part data15_8 0 2962))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 1141 2872 (by decide +kernel)) (Block.ok.part holds15_8 0 2962 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 3369 643) (Block.add data15_6 (Block.part data15_7 0 1141)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 3369 643 (by decide +kernel)) (Block.ok.add holds15_6 (Block.ok.part holds15_7 0 1141 (by decide +kernel))))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 1541 2472) (Block.part data15_5 0 3369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 1541 2472 (by decide +kernel)) (Block.ok.part holds15_5 0 3369 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 3717 296) (Block.add data15_3 (Block.part data15_4 0 1541)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 3717 296 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 1541 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1842 2171) (Block.part data15_2 0 3717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1842 2171 (by decide +kernel)) (Block.ok.part holds15_2 0 3717 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1842 (by decide +kernel)))

theorem holds13_17 : Block.ok 16 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_22 2871 1140) data14_23)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_22 2871 1140 (by decide +kernel)) holds14_23)

theorem holds13_16 : Block.ok 16 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_21 1833 2178) (Block.part data14_22 0 2871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 1833 2178 (by decide +kernel)) (Block.ok.part holds14_22 0 2871 (by decide +kernel)))

theorem holds13_15 : Block.ok 16 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_20 711 3300) (Block.part data14_21 0 1833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 711 3300 (by decide +kernel)) (Block.ok.part holds14_21 0 1833 (by decide +kernel)))
