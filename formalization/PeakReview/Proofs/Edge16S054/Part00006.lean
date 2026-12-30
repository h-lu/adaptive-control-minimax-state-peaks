module

public import PeakReview.Proofs.Edge16S054S000.Part00005
public import PeakReview.Proofs.Edge16S054S001.Part00004
public import PeakReview.Proofs.Edge16S054S002.Part00003
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S054.Data

/-! Terminal root 16. The kernel checks every transition on 168,819 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S054
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds27_35 : Block.ok 16 data27_35 :=
  Block.pass (b := (Block.part Edge16S054S002.data0_11 534 3383)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S054S002.holds0_11 534 3383 (by decide +kernel))

theorem holds27_34 : Block.ok 16 data27_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S002.data0_10 653 3263) (Block.part Edge16S054S002.data0_11 0 534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S002.holds0_10 653 3263 (by decide +kernel)) (Block.ok.part Edge16S054S002.holds0_11 0 534 (by decide +kernel)))

theorem holds27_33 : Block.ok 16 data27_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S002.data0_9 823 3094) (Block.part Edge16S054S002.data0_10 0 653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S002.holds0_9 823 3094 (by decide +kernel)) (Block.ok.part Edge16S054S002.holds0_10 0 653 (by decide +kernel)))

theorem holds27_32 : Block.ok 16 data27_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S002.data0_8 1194 2722) (Block.part Edge16S054S002.data0_9 0 823))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S002.holds0_8 1194 2722 (by decide +kernel)) (Block.ok.part Edge16S054S002.holds0_9 0 823 (by decide +kernel)))

theorem holds27_31 : Block.ok 16 data27_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S002.data0_7 1647 2270) (Block.part Edge16S054S002.data0_8 0 1194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S002.holds0_7 1647 2270 (by decide +kernel)) (Block.ok.part Edge16S054S002.holds0_8 0 1194 (by decide +kernel)))

theorem holds27_30 : Block.ok 16 data27_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S002.data0_6 2372 1544) (Block.part Edge16S054S002.data0_7 0 1647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S002.holds0_6 2372 1544 (by decide +kernel)) (Block.ok.part Edge16S054S002.holds0_7 0 1647 (by decide +kernel)))

theorem holds27_29 : Block.ok 16 data27_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S002.data0_5 3183 734) (Block.part Edge16S054S002.data0_6 0 2372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S002.holds0_5 3183 734 (by decide +kernel)) (Block.ok.part Edge16S054S002.holds0_6 0 2372 (by decide +kernel)))

theorem holds27_28 : Block.ok 16 data27_28 :=
  Block.pass (b := (Block.part Edge16S054S002.data0_5 2 3181)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S054S002.holds0_5 2 3181 (by decide +kernel))

theorem holds27_27 : Block.ok 16 data27_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S002.data0_4 837 3079) (Block.part Edge16S054S002.data0_5 0 2))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S002.holds0_4 837 3079 (by decide +kernel)) (Block.ok.part Edge16S054S002.holds0_5 0 2 (by decide +kernel)))

theorem holds27_26 : Block.ok 16 data27_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S002.data0_3 1612 2305) (Block.part Edge16S054S002.data0_4 0 837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S002.holds0_3 1612 2305 (by decide +kernel)) (Block.ok.part Edge16S054S002.holds0_4 0 837 (by decide +kernel)))

theorem holds27_25 : Block.ok 16 data27_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S002.data0_2 2214 1702) (Block.part Edge16S054S002.data0_3 0 1612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S002.holds0_2 2214 1702 (by decide +kernel)) (Block.ok.part Edge16S054S002.holds0_3 0 1612 (by decide +kernel)))

theorem holds27_24 : Block.ok 16 data27_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S002.data0_1 2686 1231) (Block.part Edge16S054S002.data0_2 0 2214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S002.holds0_1 2686 1231 (by decide +kernel)) (Block.ok.part Edge16S054S002.holds0_2 0 2214 (by decide +kernel)))

theorem holds27_23 : Block.ok 16 data27_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S002.data0_0 3052 864) (Block.part Edge16S054S002.data0_1 0 2686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S002.holds0_0 3052 864 (by decide +kernel)) (Block.ok.part Edge16S054S002.holds0_1 0 2686 (by decide +kernel)))

theorem holds27_22 : Block.ok 16 data27_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S001.data0_11 3146 771) (Block.part Edge16S054S002.data0_0 0 3052))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S001.holds0_11 3146 771 (by decide +kernel)) (Block.ok.part Edge16S054S002.holds0_0 0 3052 (by decide +kernel)))

theorem holds27_21 : Block.ok 16 data27_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S001.data0_10 3220 696) (Block.part Edge16S054S001.data0_11 0 3146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S001.holds0_10 3220 696 (by decide +kernel)) (Block.ok.part Edge16S054S001.holds0_11 0 3146 (by decide +kernel)))

theorem holds27_20 : Block.ok 16 data27_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S001.data0_9 3456 461) (Block.part Edge16S054S001.data0_10 0 3220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S001.holds0_9 3456 461 (by decide +kernel)) (Block.ok.part Edge16S054S001.holds0_10 0 3220 (by decide +kernel)))

theorem holds27_19 : Block.ok 16 data27_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S001.data0_8 3677 239) (Block.part Edge16S054S001.data0_9 0 3456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S001.holds0_8 3677 239 (by decide +kernel)) (Block.ok.part Edge16S054S001.holds0_9 0 3456 (by decide +kernel)))

theorem holds27_18 : Block.ok 16 data27_18 :=
  Block.pass (b := (Block.part Edge16S054S001.data0_8 235 3442)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S054S001.holds0_8 235 3442 (by decide +kernel))

theorem holds27_17 : Block.ok 16 data27_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S001.data0_7 841 3076) (Block.part Edge16S054S001.data0_8 0 235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S001.holds0_7 841 3076 (by decide +kernel)) (Block.ok.part Edge16S054S001.holds0_8 0 235 (by decide +kernel)))

theorem holds27_16 : Block.ok 16 data27_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S001.data0_6 1160 2756) (Block.part Edge16S054S001.data0_7 0 841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S001.holds0_6 1160 2756 (by decide +kernel)) (Block.ok.part Edge16S054S001.holds0_7 0 841 (by decide +kernel)))

theorem holds27_15 : Block.ok 16 data27_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S001.data0_5 894 3023) (Block.part Edge16S054S001.data0_6 0 1160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S001.holds0_5 894 3023 (by decide +kernel)) (Block.ok.part Edge16S054S001.holds0_6 0 1160 (by decide +kernel)))

theorem holds27_14 : Block.ok 16 data27_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S001.data0_4 526 3390) (Block.part Edge16S054S001.data0_5 0 894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S001.holds0_4 526 3390 (by decide +kernel)) (Block.ok.part Edge16S054S001.holds0_5 0 894 (by decide +kernel)))

theorem holds27_13 : Block.ok 16 data27_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S001.data0_3 52 3865) (Block.part Edge16S054S001.data0_4 0 526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S001.holds0_3 52 3865 (by decide +kernel)) (Block.ok.part Edge16S054S001.holds0_4 0 526 (by decide +kernel)))

theorem holds27_12 : Block.ok 16 data27_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S001.data0_1 3515 402) (Block.add Edge16S054S001.data0_2 (Block.part Edge16S054S001.data0_3 0 52)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S001.holds0_1 3515 402 (by decide +kernel)) (Block.ok.add Edge16S054S001.holds0_2 (Block.ok.part Edge16S054S001.holds0_3 0 52 (by decide +kernel))))

theorem holds27_11 : Block.ok 16 data27_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S001.data0_0 2993 923) (Block.part Edge16S054S001.data0_1 0 3515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S001.holds0_0 2993 923 (by decide +kernel)) (Block.ok.part Edge16S054S001.holds0_1 0 3515 (by decide +kernel)))

theorem holds27_10 : Block.ok 16 data27_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S000.data0_11 2338 1579) (Block.part Edge16S054S001.data0_0 0 2993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S000.holds0_11 2338 1579 (by decide +kernel)) (Block.ok.part Edge16S054S001.holds0_0 0 2993 (by decide +kernel)))

theorem holds27_9 : Block.ok 16 data27_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S000.data0_10 1524 2392) (Block.part Edge16S054S000.data0_11 0 2338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S000.holds0_10 1524 2392 (by decide +kernel)) (Block.ok.part Edge16S054S000.holds0_11 0 2338 (by decide +kernel)))

theorem holds27_8 : Block.ok 16 data27_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S000.data0_9 556 3361) (Block.part Edge16S054S000.data0_10 0 1524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S000.holds0_9 556 3361 (by decide +kernel)) (Block.ok.part Edge16S054S000.holds0_10 0 1524 (by decide +kernel)))

theorem holds27_7 : Block.ok 16 data27_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S000.data0_7 3513 404) (Block.add Edge16S054S000.data0_8 (Block.part Edge16S054S000.data0_9 0 556)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S000.holds0_7 3513 404 (by decide +kernel)) (Block.ok.add Edge16S054S000.holds0_8 (Block.ok.part Edge16S054S000.holds0_9 0 556 (by decide +kernel))))

theorem holds27_6 : Block.ok 16 data27_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S000.data0_6 2416 1500) (Block.part Edge16S054S000.data0_7 0 3513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S000.holds0_6 2416 1500 (by decide +kernel)) (Block.ok.part Edge16S054S000.holds0_7 0 3513 (by decide +kernel)))

theorem holds27_5 : Block.ok 16 data27_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S000.data0_5 1262 2654) (Block.part Edge16S054S000.data0_6 0 2416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S000.holds0_5 1262 2654 (by decide +kernel)) (Block.ok.part Edge16S054S000.holds0_6 0 2416 (by decide +kernel)))

theorem holds27_4 : Block.ok 16 data27_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S000.data0_4 35 3882) (Block.part Edge16S054S000.data0_5 0 1262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S000.holds0_4 35 3882 (by decide +kernel)) (Block.ok.part Edge16S054S000.holds0_5 0 1262 (by decide +kernel)))

theorem holds27_3 : Block.ok 16 data27_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S000.data0_2 2850 1067) (Block.add Edge16S054S000.data0_3 (Block.part Edge16S054S000.data0_4 0 35)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S000.holds0_2 2850 1067 (by decide +kernel)) (Block.ok.add Edge16S054S000.holds0_3 (Block.ok.part Edge16S054S000.holds0_4 0 35 (by decide +kernel))))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S000.data0_1 2246 1670) (Block.part Edge16S054S000.data0_2 0 2850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S000.holds0_1 2246 1670 (by decide +kernel)) (Block.ok.part Edge16S054S000.holds0_2 0 2850 (by decide +kernel)))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S054S000.data0_0 2274 1642) (Block.part Edge16S054S000.data0_1 0 2246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S054S000.holds0_0 2274 1642 (by decide +kernel)) (Block.ok.part Edge16S054S000.holds0_1 0 2246 (by decide +kernel)))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part Edge16S054S000.data0_0 0 2274)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S054S000.holds0_0 0 2274 (by decide +kernel))

theorem holds26_32 : Block.ok 16 data26_32 :=
  Block.pass (b := (Block.add (Block.part data27_34 3841 184) data27_35)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_34 3841 184 (by decide +kernel)) holds27_35)

theorem holds26_31 : Block.ok 16 data26_31 :=
  Block.pass (b := (Block.add (Block.part data27_33 3019 1005) (Block.part data27_34 0 3841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_33 3019 1005 (by decide +kernel)) (Block.ok.part holds27_34 0 3841 (by decide +kernel)))

theorem holds26_30 : Block.ok 16 data26_30 :=
  Block.pass (b := (Block.add (Block.part data27_32 2231 1794) (Block.part data27_33 0 3019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_32 2231 1794 (by decide +kernel)) (Block.ok.part holds27_33 0 3019 (by decide +kernel)))

theorem holds26_29 : Block.ok 16 data26_29 :=
  Block.pass (b := (Block.add (Block.part data27_31 1805 2220) (Block.part data27_32 0 2231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_31 1805 2220 (by decide +kernel)) (Block.ok.part holds27_32 0 2231 (by decide +kernel)))

theorem holds26_28 : Block.ok 16 data26_28 :=
  Block.pass (b := (Block.add (Block.part data27_30 1630 2394) (Block.part data27_31 0 1805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_30 1630 2394 (by decide +kernel)) (Block.ok.part holds27_31 0 1805 (by decide +kernel)))

theorem holds26_27 : Block.ok 16 data26_27 :=
  Block.pass (b := (Block.add (Block.part data27_29 1420 2605) (Block.part data27_30 0 1630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_29 1420 2605 (by decide +kernel)) (Block.ok.part holds27_30 0 1630 (by decide +kernel)))
