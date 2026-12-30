module

public import PeakReview.Proofs.Edge16S072S000.Part00007
public import PeakReview.Proofs.Edge16S072S001.Part00009
public import PeakReview.Proofs.Edge16S072S002.Part00011
public import PeakReview.Proofs.Edge16S072S003.Part00015
public import PeakReview.Proofs.Edge16S072S004.Part00019
public import PeakReview.Proofs.Edge16S072S005.Part00021
public import PeakReview.Proofs.Edge16S072S006.Part00027
public import PeakReview.Proofs.Edge16S072S007.Part00034
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S072.Data

/-! Terminal root 16. The kernel checks every transition on 168,796 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds20_101 : Block.ok 16 data20_101 :=
  Block.pass (b := (Block.part Edge16S072S007.data0_11 841 3185)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S072S007.holds0_11 841 3185 (by decide +kernel))

theorem holds20_100 : Block.ok 16 data20_100 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S007.data0_10 1370 2655) (Block.part Edge16S072S007.data0_11 0 841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S007.holds0_10 1370 2655 (by decide +kernel)) (Block.ok.part Edge16S072S007.holds0_11 0 841 (by decide +kernel)))

theorem holds20_99 : Block.ok 16 data20_99 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S007.data0_9 1704 2321) (Block.part Edge16S072S007.data0_10 0 1370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S007.holds0_9 1704 2321 (by decide +kernel)) (Block.ok.part Edge16S072S007.holds0_10 0 1370 (by decide +kernel)))

theorem holds20_98 : Block.ok 16 data20_98 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S007.data0_8 1962 2063) (Block.part Edge16S072S007.data0_9 0 1704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S007.holds0_8 1962 2063 (by decide +kernel)) (Block.ok.part Edge16S072S007.holds0_9 0 1704 (by decide +kernel)))

theorem holds20_97 : Block.ok 16 data20_97 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S007.data0_7 2119 1907) (Block.part Edge16S072S007.data0_8 0 1962))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S007.holds0_7 2119 1907 (by decide +kernel)) (Block.ok.part Edge16S072S007.holds0_8 0 1962 (by decide +kernel)))

theorem holds20_96 : Block.ok 16 data20_96 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S007.data0_6 2415 1610) (Block.part Edge16S072S007.data0_7 0 2119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S007.holds0_6 2415 1610 (by decide +kernel)) (Block.ok.part Edge16S072S007.holds0_7 0 2119 (by decide +kernel)))

theorem holds20_95 : Block.ok 16 data20_95 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S007.data0_5 2369 1656) (Block.part Edge16S072S007.data0_6 0 2415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S007.holds0_5 2369 1656 (by decide +kernel)) (Block.ok.part Edge16S072S007.holds0_6 0 2415 (by decide +kernel)))

theorem holds20_94 : Block.ok 16 data20_94 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S007.data0_4 2249 1776) (Block.part Edge16S072S007.data0_5 0 2369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S007.holds0_4 2249 1776 (by decide +kernel)) (Block.ok.part Edge16S072S007.holds0_5 0 2369 (by decide +kernel)))

theorem holds20_93 : Block.ok 16 data20_93 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S007.data0_3 2247 1779) (Block.part Edge16S072S007.data0_4 0 2249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S007.holds0_3 2247 1779 (by decide +kernel)) (Block.ok.part Edge16S072S007.holds0_4 0 2249 (by decide +kernel)))

theorem holds20_92 : Block.ok 16 data20_92 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S007.data0_2 2389 1636) (Block.part Edge16S072S007.data0_3 0 2247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S007.holds0_2 2389 1636 (by decide +kernel)) (Block.ok.part Edge16S072S007.holds0_3 0 2247 (by decide +kernel)))

theorem holds20_91 : Block.ok 16 data20_91 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S007.data0_1 2467 1558) (Block.part Edge16S072S007.data0_2 0 2389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S007.holds0_1 2467 1558 (by decide +kernel)) (Block.ok.part Edge16S072S007.holds0_2 0 2389 (by decide +kernel)))

theorem holds20_90 : Block.ok 16 data20_90 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S007.data0_0 2530 1495) (Block.part Edge16S072S007.data0_1 0 2467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S007.holds0_0 2530 1495 (by decide +kernel)) (Block.ok.part Edge16S072S007.holds0_1 0 2467 (by decide +kernel)))

theorem holds20_89 : Block.ok 16 data20_89 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S006.data0_11 2510 1516) (Block.part Edge16S072S007.data0_0 0 2530))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S006.holds0_11 2510 1516 (by decide +kernel)) (Block.ok.part Edge16S072S007.holds0_0 0 2530 (by decide +kernel)))

theorem holds20_88 : Block.ok 16 data20_88 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S006.data0_10 2716 1309) (Block.part Edge16S072S006.data0_11 0 2510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S006.holds0_10 2716 1309 (by decide +kernel)) (Block.ok.part Edge16S072S006.holds0_11 0 2510 (by decide +kernel)))

theorem holds20_87 : Block.ok 16 data20_87 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S006.data0_9 2819 1206) (Block.part Edge16S072S006.data0_10 0 2716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S006.holds0_9 2819 1206 (by decide +kernel)) (Block.ok.part Edge16S072S006.holds0_10 0 2716 (by decide +kernel)))

theorem holds20_86 : Block.ok 16 data20_86 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S006.data0_8 2948 1077) (Block.part Edge16S072S006.data0_9 0 2819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S006.holds0_8 2948 1077 (by decide +kernel)) (Block.ok.part Edge16S072S006.holds0_9 0 2819 (by decide +kernel)))

theorem holds20_85 : Block.ok 16 data20_85 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S006.data0_7 2771 1255) (Block.part Edge16S072S006.data0_8 0 2948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S006.holds0_7 2771 1255 (by decide +kernel)) (Block.ok.part Edge16S072S006.holds0_8 0 2948 (by decide +kernel)))

theorem holds20_84 : Block.ok 16 data20_84 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S006.data0_6 2642 1383) (Block.part Edge16S072S006.data0_7 0 2771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S006.holds0_6 2642 1383 (by decide +kernel)) (Block.ok.part Edge16S072S006.holds0_7 0 2771 (by decide +kernel)))

theorem holds20_83 : Block.ok 16 data20_83 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S006.data0_5 2591 1434) (Block.part Edge16S072S006.data0_6 0 2642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S006.holds0_5 2591 1434 (by decide +kernel)) (Block.ok.part Edge16S072S006.holds0_6 0 2642 (by decide +kernel)))

theorem holds20_82 : Block.ok 16 data20_82 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S006.data0_4 2634 1391) (Block.part Edge16S072S006.data0_5 0 2591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S006.holds0_4 2634 1391 (by decide +kernel)) (Block.ok.part Edge16S072S006.holds0_5 0 2591 (by decide +kernel)))

theorem holds20_81 : Block.ok 16 data20_81 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S006.data0_3 2657 1369) (Block.part Edge16S072S006.data0_4 0 2634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S006.holds0_3 2657 1369 (by decide +kernel)) (Block.ok.part Edge16S072S006.holds0_4 0 2634 (by decide +kernel)))

theorem holds20_80 : Block.ok 16 data20_80 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S006.data0_2 2605 1420) (Block.part Edge16S072S006.data0_3 0 2657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S006.holds0_2 2605 1420 (by decide +kernel)) (Block.ok.part Edge16S072S006.holds0_3 0 2657 (by decide +kernel)))

theorem holds20_79 : Block.ok 16 data20_79 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S006.data0_1 2625 1400) (Block.part Edge16S072S006.data0_2 0 2605))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S006.holds0_1 2625 1400 (by decide +kernel)) (Block.ok.part Edge16S072S006.holds0_2 0 2605 (by decide +kernel)))

theorem holds20_78 : Block.ok 16 data20_78 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S006.data0_0 2611 1414) (Block.part Edge16S072S006.data0_1 0 2625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S006.holds0_0 2611 1414 (by decide +kernel)) (Block.ok.part Edge16S072S006.holds0_1 0 2625 (by decide +kernel)))

theorem holds20_77 : Block.ok 16 data20_77 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S005.data0_11 2793 1233) (Block.part Edge16S072S006.data0_0 0 2611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S005.holds0_11 2793 1233 (by decide +kernel)) (Block.ok.part Edge16S072S006.holds0_0 0 2611 (by decide +kernel)))

theorem holds20_76 : Block.ok 16 data20_76 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S005.data0_10 2790 1235) (Block.part Edge16S072S005.data0_11 0 2793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S005.holds0_10 2790 1235 (by decide +kernel)) (Block.ok.part Edge16S072S005.holds0_11 0 2793 (by decide +kernel)))

theorem holds20_75 : Block.ok 16 data20_75 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S005.data0_9 2733 1292) (Block.part Edge16S072S005.data0_10 0 2790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S005.holds0_9 2733 1292 (by decide +kernel)) (Block.ok.part Edge16S072S005.holds0_10 0 2790 (by decide +kernel)))

theorem holds20_74 : Block.ok 16 data20_74 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S005.data0_8 2587 1438) (Block.part Edge16S072S005.data0_9 0 2733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S005.holds0_8 2587 1438 (by decide +kernel)) (Block.ok.part Edge16S072S005.holds0_9 0 2733 (by decide +kernel)))

theorem holds20_73 : Block.ok 16 data20_73 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S005.data0_7 2533 1492) (Block.part Edge16S072S005.data0_8 0 2587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S005.holds0_7 2533 1492 (by decide +kernel)) (Block.ok.part Edge16S072S005.holds0_8 0 2587 (by decide +kernel)))

theorem holds20_72 : Block.ok 16 data20_72 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S005.data0_6 2701 1324) (Block.part Edge16S072S005.data0_7 0 2533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S005.holds0_6 2701 1324 (by decide +kernel)) (Block.ok.part Edge16S072S005.holds0_7 0 2533 (by decide +kernel)))

theorem holds20_71 : Block.ok 16 data20_71 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S005.data0_5 2682 1344) (Block.part Edge16S072S005.data0_6 0 2701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S005.holds0_5 2682 1344 (by decide +kernel)) (Block.ok.part Edge16S072S005.holds0_6 0 2701 (by decide +kernel)))

theorem holds20_70 : Block.ok 16 data20_70 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S005.data0_4 2466 1559) (Block.part Edge16S072S005.data0_5 0 2682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S005.holds0_4 2466 1559 (by decide +kernel)) (Block.ok.part Edge16S072S005.holds0_5 0 2682 (by decide +kernel)))

theorem holds20_69 : Block.ok 16 data20_69 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S005.data0_3 2316 1709) (Block.part Edge16S072S005.data0_4 0 2466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S005.holds0_3 2316 1709 (by decide +kernel)) (Block.ok.part Edge16S072S005.holds0_4 0 2466 (by decide +kernel)))

theorem holds20_68 : Block.ok 16 data20_68 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S005.data0_2 2338 1687) (Block.part Edge16S072S005.data0_3 0 2316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S005.holds0_2 2338 1687 (by decide +kernel)) (Block.ok.part Edge16S072S005.holds0_3 0 2316 (by decide +kernel)))

theorem holds20_67 : Block.ok 16 data20_67 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S005.data0_1 2377 1648) (Block.part Edge16S072S005.data0_2 0 2338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S005.holds0_1 2377 1648 (by decide +kernel)) (Block.ok.part Edge16S072S005.holds0_2 0 2338 (by decide +kernel)))

theorem holds20_66 : Block.ok 16 data20_66 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S005.data0_0 2405 1620) (Block.part Edge16S072S005.data0_1 0 2377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S005.holds0_0 2405 1620 (by decide +kernel)) (Block.ok.part Edge16S072S005.holds0_1 0 2377 (by decide +kernel)))

theorem holds20_65 : Block.ok 16 data20_65 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S004.data0_11 2335 1691) (Block.part Edge16S072S005.data0_0 0 2405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S004.holds0_11 2335 1691 (by decide +kernel)) (Block.ok.part Edge16S072S005.holds0_0 0 2405 (by decide +kernel)))

theorem holds20_64 : Block.ok 16 data20_64 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S004.data0_10 2196 1829) (Block.part Edge16S072S004.data0_11 0 2335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S004.holds0_10 2196 1829 (by decide +kernel)) (Block.ok.part Edge16S072S004.holds0_11 0 2335 (by decide +kernel)))

theorem holds20_63 : Block.ok 16 data20_63 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S004.data0_9 2104 1921) (Block.part Edge16S072S004.data0_10 0 2196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S004.holds0_9 2104 1921 (by decide +kernel)) (Block.ok.part Edge16S072S004.holds0_10 0 2196 (by decide +kernel)))

theorem holds20_62 : Block.ok 16 data20_62 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S004.data0_8 2081 1944) (Block.part Edge16S072S004.data0_9 0 2104))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S004.holds0_8 2081 1944 (by decide +kernel)) (Block.ok.part Edge16S072S004.holds0_9 0 2104 (by decide +kernel)))

theorem holds20_61 : Block.ok 16 data20_61 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S004.data0_7 2107 1919) (Block.part Edge16S072S004.data0_8 0 2081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S004.holds0_7 2107 1919 (by decide +kernel)) (Block.ok.part Edge16S072S004.holds0_8 0 2081 (by decide +kernel)))

theorem holds20_60 : Block.ok 16 data20_60 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S004.data0_6 2145 1880) (Block.part Edge16S072S004.data0_7 0 2107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S004.holds0_6 2145 1880 (by decide +kernel)) (Block.ok.part Edge16S072S004.holds0_7 0 2107 (by decide +kernel)))
