module

public import PeakReview.Proofs.Edge16S102.Part00076

/-! Terminal root 16. The kernel checks every transition on 161,822 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_17 660 3338) (Block.part data17_18 0 2004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 660 3338 (by decide +kernel)) (Block.ok.part holds17_18 0 2004 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 3328 670) (Block.add data17_16 (Block.part data17_17 0 660)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 3328 670 (by decide +kernel)) (Block.ok.add holds17_16 (Block.ok.part holds17_17 0 660 (by decide +kernel))))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 2015 1983) (Block.part data17_15 0 3328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 2015 1983 (by decide +kernel)) (Block.ok.part holds17_15 0 3328 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_13 720 3277) (Block.part data17_14 0 2015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 720 3277 (by decide +kernel)) (Block.ok.part holds17_14 0 2015 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 3337 660) (Block.add data17_12 (Block.part data17_13 0 720)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 3337 660 (by decide +kernel)) (Block.ok.add holds17_12 (Block.ok.part holds17_13 0 720 (by decide +kernel))))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 2089 1909) (Block.part data17_11 0 3337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 2089 1909 (by decide +kernel)) (Block.ok.part holds17_11 0 3337 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_9 851 3146) (Block.part data17_10 0 2089))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 851 3146 (by decide +kernel)) (Block.ok.part holds17_10 0 2089 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 3552 446) (Block.add data17_8 (Block.part data17_9 0 851)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3552 446 (by decide +kernel)) (Block.ok.add holds17_8 (Block.ok.part holds17_9 0 851 (by decide +kernel))))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 2280 1717) (Block.part data17_7 0 3552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2280 1717 (by decide +kernel)) (Block.ok.part holds17_7 0 3552 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 1006 2992) (Block.part data17_6 0 2280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 1006 2992 (by decide +kernel)) (Block.ok.part holds17_6 0 2280 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3816 182) (Block.add data17_4 (Block.part data17_5 0 1006)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3816 182 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 1006 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2675 1322) (Block.part data17_3 0 3816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2675 1322 (by decide +kernel)) (Block.ok.part holds17_3 0 3816 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1366 2632) (Block.part data17_2 0 2675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1366 2632 (by decide +kernel)) (Block.ok.part holds17_2 0 2675 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1366 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_21 2622 1309) data16_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 2622 1309 (by decide +kernel)) holds16_22)

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_20 1320 2610) (Block.part data16_21 0 2622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 1320 2610 (by decide +kernel)) (Block.ok.part holds16_21 0 2622 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_19 172 3759) (Block.part data16_20 0 1320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 172 3759 (by decide +kernel)) (Block.ok.part holds16_20 0 1320 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_17 2725 1205) (Block.add data16_18 (Block.part data16_19 0 172)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 2725 1205 (by decide +kernel)) (Block.ok.add holds16_18 (Block.ok.part holds16_19 0 172 (by decide +kernel))))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_16 1408 2523) (Block.part data16_17 0 2725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 1408 2523 (by decide +kernel)) (Block.ok.part holds16_17 0 2725 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_15 52 3879) (Block.part data16_16 0 1408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 52 3879 (by decide +kernel)) (Block.ok.part holds16_16 0 1408 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 2536 1395) (Block.add data16_14 (Block.part data16_15 0 52)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 2536 1395 (by decide +kernel)) (Block.ok.add holds16_14 (Block.ok.part holds16_15 0 52 (by decide +kernel))))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 1018 2913) (Block.part data16_13 0 2536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 1018 2913 (by decide +kernel)) (Block.ok.part holds16_13 0 2536 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 3479 452) (Block.add data16_11 (Block.part data16_12 0 1018)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 3479 452 (by decide +kernel)) (Block.ok.add holds16_11 (Block.ok.part holds16_12 0 1018 (by decide +kernel))))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 2045 1886) (Block.part data16_10 0 3479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 2045 1886 (by decide +kernel)) (Block.ok.part holds16_10 0 3479 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 626 3304) (Block.part data16_9 0 2045))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 626 3304 (by decide +kernel)) (Block.ok.part holds16_9 0 2045 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 3130 801) (Block.add data16_7 (Block.part data16_8 0 626)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 3130 801 (by decide +kernel)) (Block.ok.add holds16_7 (Block.ok.part holds16_8 0 626 (by decide +kernel))))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 1634 2296) (Block.part data16_6 0 3130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 1634 2296 (by decide +kernel)) (Block.ok.part holds16_6 0 3130 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 232 3699) (Block.part data16_5 0 1634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 232 3699 (by decide +kernel)) (Block.ok.part holds16_5 0 1634 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2768 1162) (Block.add data16_3 (Block.part data16_4 0 232)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2768 1162 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 232 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1350 2581) (Block.part data16_2 0 2768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1350 2581 (by decide +kernel)) (Block.ok.part holds16_2 0 2768 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1350 (by decide +kernel)))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_15 2909 949) data15_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 2909 949 (by decide +kernel)) holds15_16)

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_14 1888 1970) (Block.part data15_15 0 2909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 1888 1970 (by decide +kernel)) (Block.ok.part holds15_15 0 2909 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_13 903 2954) (Block.part data15_14 0 1888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 903 2954 (by decide +kernel)) (Block.ok.part holds15_14 0 1888 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_11 3742 116) (Block.add data15_12 (Block.part data15_13 0 903)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 3742 116 (by decide +kernel)) (Block.ok.add holds15_12 (Block.ok.part holds15_13 0 903 (by decide +kernel))))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 2470 1387) (Block.part data15_11 0 3742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 2470 1387 (by decide +kernel)) (Block.ok.part holds15_11 0 3742 (by decide +kernel)))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 1138 2720) (Block.part data15_10 0 2470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 1138 2720 (by decide +kernel)) (Block.ok.part holds15_10 0 2470 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 3688 170) (Block.add data15_8 (Block.part data15_9 0 1138)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 3688 170 (by decide +kernel)) (Block.ok.add holds15_8 (Block.ok.part holds15_9 0 1138 (by decide +kernel))))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 2347 1510) (Block.part data15_7 0 3688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 2347 1510 (by decide +kernel)) (Block.ok.part holds15_7 0 3688 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 990 2868) (Block.part data15_6 0 2347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 990 2868 (by decide +kernel)) (Block.ok.part holds15_6 0 2347 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 3511 346) (Block.add data15_4 (Block.part data15_5 0 990)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 3511 346 (by decide +kernel)) (Block.ok.add holds15_4 (Block.ok.part holds15_5 0 990 (by decide +kernel))))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2344 1514) (Block.part data15_3 0 3511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2344 1514 (by decide +kernel)) (Block.ok.part holds15_3 0 3511 (by decide +kernel)))
