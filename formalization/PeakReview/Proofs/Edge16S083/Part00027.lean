module

public import PeakReview.Proofs.Edge16S083.Part00020

/-! Terminal root 16. The kernel checks every transition on 164,574 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S083
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_14 485 3483) (Block.part data18_15 0 1746))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 485 3483 (by decide +kernel)) (Block.ok.part holds18_15 0 1746 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 3192 775) (Block.add data18_13 (Block.part data18_14 0 485)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 3192 775 (by decide +kernel)) (Block.ok.add holds18_13 (Block.ok.part holds18_14 0 485 (by decide +kernel))))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 2073 1895) (Block.part data18_12 0 3192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 2073 1895 (by decide +kernel)) (Block.ok.part holds18_12 0 3192 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_10 915 3052) (Block.part data18_11 0 2073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 915 3052 (by decide +kernel)) (Block.ok.part holds18_11 0 2073 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 3780 188) (Block.add data18_9 (Block.part data18_10 0 915)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 3780 188 (by decide +kernel)) (Block.ok.add holds18_9 (Block.ok.part holds18_10 0 915 (by decide +kernel))))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 2586 1381) (Block.part data18_8 0 3780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2586 1381 (by decide +kernel)) (Block.ok.part holds18_8 0 3780 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 1514 2453) (Block.part data18_7 0 2586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1514 2453 (by decide +kernel)) (Block.ok.part holds18_7 0 2586 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 317 3651) (Block.part data18_6 0 1514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 317 3651 (by decide +kernel)) (Block.ok.part holds18_6 0 1514 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 3282 685) (Block.add data18_4 (Block.part data18_5 0 317)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3282 685 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 317 (by decide +kernel))))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2202 1766) (Block.part data18_3 0 3282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2202 1766 (by decide +kernel)) (Block.ok.part holds18_3 0 3282 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1157 2810) (Block.part data18_2 0 2202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1157 2810 (by decide +kernel)) (Block.ok.part holds18_2 0 2202 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1157 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 2796 1194) data17_20)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 2796 1194 (by decide +kernel)) holds17_20)

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_18 1421 2569) (Block.part data17_19 0 2796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 1421 2569 (by decide +kernel)) (Block.ok.part holds17_19 0 2796 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_17 23 3966) (Block.part data17_18 0 1421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 23 3966 (by decide +kernel)) (Block.ok.part holds17_18 0 1421 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 2662 1328) (Block.add data17_16 (Block.part data17_17 0 23)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 2662 1328 (by decide +kernel)) (Block.ok.add holds17_16 (Block.ok.part holds17_17 0 23 (by decide +kernel))))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 1329 2660) (Block.part data17_15 0 2662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 1329 2660 (by decide +kernel)) (Block.ok.part holds17_15 0 2662 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 3921 69) (Block.add data17_13 (Block.part data17_14 0 1329)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3921 69 (by decide +kernel)) (Block.ok.add holds17_13 (Block.ok.part holds17_14 0 1329 (by decide +kernel))))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 2463 1527) (Block.part data17_12 0 3921))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2463 1527 (by decide +kernel)) (Block.ok.part holds17_12 0 3921 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 1147 2842) (Block.part data17_11 0 2463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1147 2842 (by decide +kernel)) (Block.ok.part holds17_11 0 2463 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 3789 201) (Block.add data17_9 (Block.part data17_10 0 1147)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 3789 201 (by decide +kernel)) (Block.ok.add holds17_9 (Block.ok.part holds17_10 0 1147 (by decide +kernel))))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 2599 1390) (Block.part data17_8 0 3789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 2599 1390 (by decide +kernel)) (Block.ok.part holds17_8 0 3789 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 1436 2554) (Block.part data17_7 0 2599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1436 2554 (by decide +kernel)) (Block.ok.part holds17_7 0 2599 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 283 3707) (Block.part data17_6 0 1436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 283 3707 (by decide +kernel)) (Block.ok.part holds17_6 0 1436 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3171 818) (Block.add data17_4 (Block.part data17_5 0 283)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3171 818 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 283 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2254 1736) (Block.part data17_3 0 3171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2254 1736 (by decide +kernel)) (Block.ok.part holds17_3 0 3171 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1218 2772) (Block.part data17_2 0 2254))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1218 2772 (by decide +kernel)) (Block.ok.part holds17_2 0 2254 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1218 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_14 2243 1623) data16_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 2243 1623 (by decide +kernel)) holds16_15)

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_13 559 3308) (Block.part data16_14 0 2243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 559 3308 (by decide +kernel)) (Block.ok.part holds16_14 0 2243 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 2699 1168) (Block.add data16_12 (Block.part data16_13 0 559)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 2699 1168 (by decide +kernel)) (Block.ok.add holds16_12 (Block.ok.part holds16_13 0 559 (by decide +kernel))))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_10 1036 2830) (Block.part data16_11 0 2699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 1036 2830 (by decide +kernel)) (Block.ok.part holds16_11 0 2699 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 3089 777) (Block.add data16_9 (Block.part data16_10 0 1036)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 3089 777 (by decide +kernel)) (Block.ok.add holds16_9 (Block.ok.part holds16_10 0 1036 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_7 1271 2596) (Block.part data16_8 0 3089))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 1271 2596 (by decide +kernel)) (Block.ok.part holds16_8 0 3089 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 3278 589) (Block.add data16_6 (Block.part data16_7 0 1271)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3278 589 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 1271 (by decide +kernel))))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 1527 2339) (Block.part data16_5 0 3278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1527 2339 (by decide +kernel)) (Block.ok.part holds16_5 0 3278 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 3622 244) (Block.add data16_3 (Block.part data16_4 0 1527)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3622 244 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 1527 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1794 2073) (Block.part data16_2 0 3622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1794 2073 (by decide +kernel)) (Block.ok.part holds16_2 0 3622 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1794 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 3303 683) data15_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 3303 683 (by decide +kernel)) holds15_10)

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 2641 1345) (Block.part data15_9 0 3303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 2641 1345 (by decide +kernel)) (Block.ok.part holds15_9 0 3303 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 1881 2105) (Block.part data15_8 0 2641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 1881 2105 (by decide +kernel)) (Block.ok.part holds15_8 0 2641 (by decide +kernel)))
