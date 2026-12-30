module

public import PeakReview.Proofs.Edge20S015.Part00075

/-! Terminal root 20. The kernel checks every transition on 163,481 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S015
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds10_12 : Block.ok 20 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_12 3855 42) (Block.add data11_13 (Block.part data11_14 0 156)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 3855 42 (by decide +kernel)) (Block.ok.add holds11_13 (Block.ok.part holds11_14 0 156 (by decide +kernel))))

theorem holds10_11 : Block.ok 20 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_11 3640 258) (Block.part data11_12 0 3855))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 3640 258 (by decide +kernel)) (Block.ok.part holds11_12 0 3855 (by decide +kernel)))

theorem holds10_10 : Block.ok 20 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_10 3494 403) (Block.part data11_11 0 3640))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 3494 403 (by decide +kernel)) (Block.ok.part holds11_11 0 3640 (by decide +kernel)))

theorem holds10_9 : Block.ok 20 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_9 3241 656) (Block.part data11_10 0 3494))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 3241 656 (by decide +kernel)) (Block.ok.part holds11_10 0 3494 (by decide +kernel)))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_8 2979 918) (Block.part data11_9 0 3241))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 2979 918 (by decide +kernel)) (Block.ok.part holds11_9 0 3241 (by decide +kernel)))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_7 2786 1111) (Block.part data11_8 0 2979))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 2786 1111 (by decide +kernel)) (Block.ok.part holds11_8 0 2979 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_6 2582 1315) (Block.part data11_7 0 2786))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 2582 1315 (by decide +kernel)) (Block.ok.part holds11_7 0 2786 (by decide +kernel)))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_5 2293 1604) (Block.part data11_6 0 2582))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 2293 1604 (by decide +kernel)) (Block.ok.part holds11_6 0 2582 (by decide +kernel)))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_4 1915 1982) (Block.part data11_5 0 2293))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 1915 1982 (by decide +kernel)) (Block.ok.part holds11_5 0 2293 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_3 1433 2464) (Block.part data11_4 0 1915))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 1433 2464 (by decide +kernel)) (Block.ok.part holds11_4 0 1915 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_2 984 2913) (Block.part data11_3 0 1433))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 984 2913 (by decide +kernel)) (Block.ok.part holds11_3 0 1433 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_1 536 3361) (Block.part data11_2 0 984))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 536 3361 (by decide +kernel)) (Block.ok.part holds11_2 0 984 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 536))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 536 (by decide +kernel)))

theorem holds9_18 : Block.ok 20 data9_18 :=
  Block.pass (b := (Block.add (Block.part data10_20 3563 328) data10_21)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_20 3563 328 (by decide +kernel)) holds10_21)

theorem holds9_17 : Block.ok 20 data9_17 :=
  Block.pass (b := (Block.add (Block.part data10_19 3243 649) (Block.part data10_20 0 3563))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_19 3243 649 (by decide +kernel)) (Block.ok.part holds10_20 0 3563 (by decide +kernel)))

theorem holds9_16 : Block.ok 20 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_18 3107 784) (Block.part data10_19 0 3243))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_18 3107 784 (by decide +kernel)) (Block.ok.part holds10_19 0 3243 (by decide +kernel)))

theorem holds9_15 : Block.ok 20 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_17 2867 1025) (Block.part data10_18 0 3107))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_17 2867 1025 (by decide +kernel)) (Block.ok.part holds10_18 0 3107 (by decide +kernel)))

theorem holds9_14 : Block.ok 20 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_16 2578 1313) (Block.part data10_17 0 2867))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_16 2578 1313 (by decide +kernel)) (Block.ok.part holds10_17 0 2867 (by decide +kernel)))

theorem holds9_13 : Block.ok 20 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_15 2288 1604) (Block.part data10_16 0 2578))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 2288 1604 (by decide +kernel)) (Block.ok.part holds10_16 0 2578 (by decide +kernel)))

theorem holds9_12 : Block.ok 20 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_14 2010 1881) (Block.part data10_15 0 2288))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 2010 1881 (by decide +kernel)) (Block.ok.part holds10_15 0 2288 (by decide +kernel)))

theorem holds9_11 : Block.ok 20 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_13 1401 2491) (Block.part data10_14 0 2010))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 1401 2491 (by decide +kernel)) (Block.ok.part holds10_14 0 2010 (by decide +kernel)))

theorem holds9_10 : Block.ok 20 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_12 751 3140) (Block.part data10_13 0 1401))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 751 3140 (by decide +kernel)) (Block.ok.part holds10_13 0 1401 (by decide +kernel)))

theorem holds9_9 : Block.ok 20 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_11 63 3829) (Block.part data10_12 0 751))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 63 3829 (by decide +kernel)) (Block.ok.part holds10_12 0 751 (by decide +kernel)))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_9 3196 696) (Block.add data10_10 (Block.part data10_11 0 63)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 3196 696 (by decide +kernel)) (Block.ok.add holds10_10 (Block.ok.part holds10_11 0 63 (by decide +kernel))))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_8 2617 1274) (Block.part data10_9 0 3196))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 2617 1274 (by decide +kernel)) (Block.ok.part holds10_9 0 3196 (by decide +kernel)))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_7 1911 1981) (Block.part data10_8 0 2617))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 1911 1981 (by decide +kernel)) (Block.ok.part holds10_8 0 2617 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_6 1030 2861) (Block.part data10_7 0 1911))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 1030 2861 (by decide +kernel)) (Block.ok.part holds10_7 0 1911 (by decide +kernel)))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_5 170 3722) (Block.part data10_6 0 1030))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 170 3722 (by decide +kernel)) (Block.ok.part holds10_6 0 1030 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 3094 798) (Block.add data10_4 (Block.part data10_5 0 170)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3094 798 (by decide +kernel)) (Block.ok.add holds10_4 (Block.ok.part holds10_5 0 170 (by decide +kernel))))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 2112 1779) (Block.part data10_3 0 3094))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2112 1779 (by decide +kernel)) (Block.ok.part holds10_3 0 3094 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 1033 2859) (Block.part data10_2 0 2112))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 1033 2859 (by decide +kernel)) (Block.ok.part holds10_2 0 2112 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 1033))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 1033 (by decide +kernel)))

theorem holds8_14 : Block.ok 20 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_17 3212 728) data9_18)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 3212 728 (by decide +kernel)) holds9_18)

theorem holds8_13 : Block.ok 20 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_16 2470 1471) (Block.part data9_17 0 3212))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 2470 1471 (by decide +kernel)) (Block.ok.part holds9_17 0 3212 (by decide +kernel)))

theorem holds8_12 : Block.ok 20 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_15 1614 2326) (Block.part data9_16 0 2470))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 1614 2326 (by decide +kernel)) (Block.ok.part holds9_16 0 2470 (by decide +kernel)))

theorem holds8_11 : Block.ok 20 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_14 722 3219) (Block.part data9_15 0 1614))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 722 3219 (by decide +kernel)) (Block.ok.part holds9_15 0 1614 (by decide +kernel)))

theorem holds8_10 : Block.ok 20 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_12 3769 171) (Block.add data9_13 (Block.part data9_14 0 722)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 3769 171 (by decide +kernel)) (Block.ok.add holds9_13 (Block.ok.part holds9_14 0 722 (by decide +kernel))))

theorem holds8_9 : Block.ok 20 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_11 2800 1141) (Block.part data9_12 0 3769))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 2800 1141 (by decide +kernel)) (Block.ok.part holds9_12 0 3769 (by decide +kernel)))

theorem holds8_8 : Block.ok 20 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_10 1825 2115) (Block.part data9_11 0 2800))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 1825 2115 (by decide +kernel)) (Block.ok.part holds9_11 0 2800 (by decide +kernel)))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_9 804 3137) (Block.part data9_10 0 1825))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 804 3137 (by decide +kernel)) (Block.ok.part holds9_10 0 1825 (by decide +kernel)))

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_7 3652 289) (Block.add data9_8 (Block.part data9_9 0 804)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 3652 289 (by decide +kernel)) (Block.ok.add holds9_8 (Block.ok.part holds9_9 0 804 (by decide +kernel))))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_6 2532 1408) (Block.part data9_7 0 3652))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 2532 1408 (by decide +kernel)) (Block.ok.part holds9_7 0 3652 (by decide +kernel)))
