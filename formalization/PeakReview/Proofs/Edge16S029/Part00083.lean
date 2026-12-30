module

public import PeakReview.Proofs.Edge16S029.Part00076

/-! Terminal root 16. The kernel checks every transition on 165,271 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_23 1878 2139) (Block.part data17_24 0 3366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 1878 2139 (by decide +kernel)) (Block.ok.part holds17_24 0 3366 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_22 648 3368) (Block.part data17_23 0 1878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 648 3368 (by decide +kernel)) (Block.ok.part holds17_23 0 1878 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_20 3239 777) (Block.add data17_21 (Block.part data17_22 0 648)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 3239 777 (by decide +kernel)) (Block.ok.add holds17_21 (Block.ok.part holds17_22 0 648 (by decide +kernel))))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 1935 2082) (Block.part data17_20 0 3239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 1935 2082 (by decide +kernel)) (Block.ok.part holds17_20 0 3239 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_18 701 3315) (Block.part data17_19 0 1935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 701 3315 (by decide +kernel)) (Block.ok.part holds17_19 0 1935 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_16 3393 623) (Block.add data17_17 (Block.part data17_18 0 701)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 3393 623 (by decide +kernel)) (Block.ok.add holds17_17 (Block.ok.part holds17_18 0 701 (by decide +kernel))))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 1973 2044) (Block.part data17_16 0 3393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 1973 2044 (by decide +kernel)) (Block.ok.part holds17_16 0 3393 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 810 3206) (Block.part data17_15 0 1973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 810 3206 (by decide +kernel)) (Block.ok.part holds17_15 0 1973 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 3709 307) (Block.add data17_13 (Block.part data17_14 0 810)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3709 307 (by decide +kernel)) (Block.ok.add holds17_13 (Block.ok.part holds17_14 0 810 (by decide +kernel))))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 2635 1382) (Block.part data17_12 0 3709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2635 1382 (by decide +kernel)) (Block.ok.part holds17_12 0 3709 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 1319 2697) (Block.part data17_11 0 2635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1319 2697 (by decide +kernel)) (Block.ok.part holds17_11 0 2635 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_9 109 3908) (Block.part data17_10 0 1319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 109 3908 (by decide +kernel)) (Block.ok.part holds17_10 0 1319 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 3105 912) (Block.add data17_8 (Block.part data17_9 0 109)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3105 912 (by decide +kernel)) (Block.ok.add holds17_8 (Block.ok.part holds17_9 0 109 (by decide +kernel))))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 2082 1934) (Block.part data17_7 0 3105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2082 1934 (by decide +kernel)) (Block.ok.part holds17_7 0 3105 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 1067 2950) (Block.part data17_6 0 2082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 1067 2950 (by decide +kernel)) (Block.ok.part holds17_6 0 2082 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3927 90) (Block.add data17_4 (Block.part data17_5 0 1067)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3927 90 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 1067 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2764 1252) (Block.part data17_3 0 3927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2764 1252 (by decide +kernel)) (Block.ok.part holds17_3 0 3927 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1460 2557) (Block.part data17_2 0 2764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1460 2557 (by decide +kernel)) (Block.ok.part holds17_2 0 2764 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1460 (by decide +kernel)))

theorem holds15_22 : Block.ok 16 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_29 2556 1467) data16_30)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 2556 1467 (by decide +kernel)) holds16_30)

theorem holds15_21 : Block.ok 16 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_28 1106 2918) (Block.part data16_29 0 2556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 1106 2918 (by decide +kernel)) (Block.ok.part holds16_29 0 2556 (by decide +kernel)))

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_26 3611 413) (Block.add data16_27 (Block.part data16_28 0 1106)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 3611 413 (by decide +kernel)) (Block.ok.add holds16_27 (Block.ok.part holds16_28 0 1106 (by decide +kernel))))

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_25 2053 1970) (Block.part data16_26 0 3611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 2053 1970 (by decide +kernel)) (Block.ok.part holds16_26 0 3611 (by decide +kernel)))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_24 477 3547) (Block.part data16_25 0 2053))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 477 3547 (by decide +kernel)) (Block.ok.part holds16_25 0 2053 (by decide +kernel)))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_22 2934 1090) (Block.add data16_23 (Block.part data16_24 0 477)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 2934 1090 (by decide +kernel)) (Block.ok.add holds16_23 (Block.ok.part holds16_24 0 477 (by decide +kernel))))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_21 1399 2624) (Block.part data16_22 0 2934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 1399 2624 (by decide +kernel)) (Block.ok.part holds16_22 0 2934 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_19 3872 151) (Block.add data16_20 (Block.part data16_21 0 1399)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 3872 151 (by decide +kernel)) (Block.ok.add holds16_20 (Block.ok.part holds16_21 0 1399 (by decide +kernel))))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_18 2341 1683) (Block.part data16_19 0 3872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2341 1683 (by decide +kernel)) (Block.ok.part holds16_19 0 3872 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_17 867 3156) (Block.part data16_18 0 2341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 867 3156 (by decide +kernel)) (Block.ok.part holds16_18 0 2341 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_15 3550 473) (Block.add data16_16 (Block.part data16_17 0 867)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3550 473 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 867 (by decide +kernel))))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_14 2159 1865) (Block.part data16_15 0 3550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 2159 1865 (by decide +kernel)) (Block.ok.part holds16_15 0 3550 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 912 3111) (Block.part data16_14 0 2159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 912 3111 (by decide +kernel)) (Block.ok.part holds16_14 0 2159 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_11 3563 460) (Block.add data16_12 (Block.part data16_13 0 912)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 3563 460 (by decide +kernel)) (Block.ok.add holds16_12 (Block.ok.part holds16_13 0 912 (by decide +kernel))))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 2345 1679) (Block.part data16_11 0 3563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 2345 1679 (by decide +kernel)) (Block.ok.part holds16_11 0 3563 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 1079 2944) (Block.part data16_10 0 2345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 1079 2944 (by decide +kernel)) (Block.ok.part holds16_10 0 2345 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 3864 159) (Block.add data16_8 (Block.part data16_9 0 1079)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 3864 159 (by decide +kernel)) (Block.ok.add holds16_8 (Block.ok.part holds16_9 0 1079 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 2599 1425) (Block.part data16_7 0 3864))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2599 1425 (by decide +kernel)) (Block.ok.part holds16_7 0 3864 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 1326 2697) (Block.part data16_6 0 2599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 1326 2697 (by decide +kernel)) (Block.ok.part holds16_6 0 2599 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 2 4022) (Block.part data16_5 0 1326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 2 4022 (by decide +kernel)) (Block.ok.part holds16_5 0 1326 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2737 1287) (Block.add data16_3 (Block.part data16_4 0 2)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2737 1287 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 2 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1434 2589) (Block.part data16_2 0 2737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1434 2589 (by decide +kernel)) (Block.ok.part holds16_2 0 2737 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1434 (by decide +kernel)))
