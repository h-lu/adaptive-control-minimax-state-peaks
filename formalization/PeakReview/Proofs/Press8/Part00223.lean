module

public import PeakReview.Proofs.Press8.Part00217

/-! Terminal root 8. The kernel checks every transition on 146,660 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds33_30 : Block.ok 8 data33_30 :=
  Block.pass (b := (Block.add (Block.part data34_35 1692 2371) (Block.part data34_36 0 2476))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_35 1692 2371 (by decide +kernel)) (Block.ok.part holds34_36 0 2476 (by decide +kernel)))

theorem holds33_29 : Block.ok 8 data33_29 :=
  Block.pass (b := (Block.add (Block.part data34_34 1030 3033) (Block.part data34_35 0 1692))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_34 1030 3033 (by decide +kernel)) (Block.ok.part holds34_35 0 1692 (by decide +kernel)))

theorem holds33_28 : Block.ok 8 data33_28 :=
  Block.pass (b := (Block.add (Block.part data34_33 230 3832) (Block.part data34_34 0 1030))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_33 230 3832 (by decide +kernel)) (Block.ok.part holds34_34 0 1030 (by decide +kernel)))

theorem holds33_27 : Block.ok 8 data33_27 :=
  Block.pass (b := (Block.add (Block.part data34_31 3585 478) (Block.add data34_32 (Block.part data34_33 0 230)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_31 3585 478 (by decide +kernel)) (Block.ok.add holds34_32 (Block.ok.part holds34_33 0 230 (by decide +kernel))))

theorem holds33_26 : Block.ok 8 data33_26 :=
  Block.pass (b := (Block.add (Block.part data34_30 2903 1160) (Block.part data34_31 0 3585))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_30 2903 1160 (by decide +kernel)) (Block.ok.part holds34_31 0 3585 (by decide +kernel)))

theorem holds33_25 : Block.ok 8 data33_25 :=
  Block.pass (b := (Block.add (Block.part data34_29 2112 1951) (Block.part data34_30 0 2903))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_29 2112 1951 (by decide +kernel)) (Block.ok.part holds34_30 0 2903 (by decide +kernel)))

theorem holds33_24 : Block.ok 8 data33_24 :=
  Block.pass (b := (Block.add (Block.part data34_28 1224 2839) (Block.part data34_29 0 2112))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_28 1224 2839 (by decide +kernel)) (Block.ok.part holds34_29 0 2112 (by decide +kernel)))

theorem holds33_23 : Block.ok 8 data33_23 :=
  Block.pass (b := (Block.add (Block.part data34_27 443 3620) (Block.part data34_28 0 1224))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_27 443 3620 (by decide +kernel)) (Block.ok.part holds34_28 0 1224 (by decide +kernel)))

theorem holds33_22 : Block.ok 8 data33_22 :=
  Block.pass (b := (Block.add (Block.part data34_25 3808 255) (Block.add data34_26 (Block.part data34_27 0 443)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_25 3808 255 (by decide +kernel)) (Block.ok.add holds34_26 (Block.ok.part holds34_27 0 443 (by decide +kernel))))

theorem holds33_21 : Block.ok 8 data33_21 :=
  Block.pass (b := (Block.add (Block.part data34_24 3031 1032) (Block.part data34_25 0 3808))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_24 3031 1032 (by decide +kernel)) (Block.ok.part holds34_25 0 3808 (by decide +kernel)))

theorem holds33_20 : Block.ok 8 data33_20 :=
  Block.pass (b := (Block.add (Block.part data34_23 2368 1695) (Block.part data34_24 0 3031))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_23 2368 1695 (by decide +kernel)) (Block.ok.part holds34_24 0 3031 (by decide +kernel)))

theorem holds33_19 : Block.ok 8 data33_19 :=
  Block.pass (b := (Block.add (Block.part data34_22 1621 2442) (Block.part data34_23 0 2368))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_22 1621 2442 (by decide +kernel)) (Block.ok.part holds34_23 0 2368 (by decide +kernel)))

theorem holds33_18 : Block.ok 8 data33_18 :=
  Block.pass (b := (Block.add (Block.part data34_21 1009 3054) (Block.part data34_22 0 1621))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_21 1009 3054 (by decide +kernel)) (Block.ok.part holds34_22 0 1621 (by decide +kernel)))

theorem holds33_17 : Block.ok 8 data33_17 :=
  Block.pass (b := (Block.add (Block.part data34_20 301 3762) (Block.part data34_21 0 1009))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_20 301 3762 (by decide +kernel)) (Block.ok.part holds34_21 0 1009 (by decide +kernel)))

theorem holds33_16 : Block.ok 8 data33_16 :=
  Block.pass (b := (Block.add (Block.part data34_18 3674 389) (Block.add data34_19 (Block.part data34_20 0 301)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_18 3674 389 (by decide +kernel)) (Block.ok.add holds34_19 (Block.ok.part holds34_20 0 301 (by decide +kernel))))

theorem holds33_15 : Block.ok 8 data33_15 :=
  Block.pass (b := (Block.add (Block.part data34_17 3070 993) (Block.part data34_18 0 3674))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_17 3070 993 (by decide +kernel)) (Block.ok.part holds34_18 0 3674 (by decide +kernel)))

theorem holds33_14 : Block.ok 8 data33_14 :=
  Block.pass (b := (Block.add (Block.part data34_16 2236 1827) (Block.part data34_17 0 3070))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_16 2236 1827 (by decide +kernel)) (Block.ok.part holds34_17 0 3070 (by decide +kernel)))

theorem holds33_13 : Block.ok 8 data33_13 :=
  Block.pass (b := (Block.add (Block.part data34_15 1571 2492) (Block.part data34_16 0 2236))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_15 1571 2492 (by decide +kernel)) (Block.ok.part holds34_16 0 2236 (by decide +kernel)))

theorem holds33_12 : Block.ok 8 data33_12 :=
  Block.pass (b := (Block.add (Block.part data34_14 789 3274) (Block.part data34_15 0 1571))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_14 789 3274 (by decide +kernel)) (Block.ok.part holds34_15 0 1571 (by decide +kernel)))

theorem holds33_11 : Block.ok 8 data33_11 :=
  Block.pass (b := (Block.add (Block.part data34_13 7 4056) (Block.part data34_14 0 789))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_13 7 4056 (by decide +kernel)) (Block.ok.part holds34_14 0 789 (by decide +kernel)))

theorem holds33_10 : Block.ok 8 data33_10 :=
  Block.pass (b := (Block.add (Block.part data34_11 3376 687) (Block.add data34_12 (Block.part data34_13 0 7)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_11 3376 687 (by decide +kernel)) (Block.ok.add holds34_12 (Block.ok.part holds34_13 0 7 (by decide +kernel))))

theorem holds33_9 : Block.ok 8 data33_9 :=
  Block.pass (b := (Block.add (Block.part data34_10 2603 1460) (Block.part data34_11 0 3376))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_10 2603 1460 (by decide +kernel)) (Block.ok.part holds34_11 0 3376 (by decide +kernel)))

theorem holds33_8 : Block.ok 8 data33_8 :=
  Block.pass (b := (Block.add (Block.part data34_9 1885 2178) (Block.part data34_10 0 2603))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_9 1885 2178 (by decide +kernel)) (Block.ok.part holds34_10 0 2603 (by decide +kernel)))

theorem holds33_7 : Block.ok 8 data33_7 :=
  Block.pass (b := (Block.add (Block.part data34_8 1222 2841) (Block.part data34_9 0 1885))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_8 1222 2841 (by decide +kernel)) (Block.ok.part holds34_9 0 1885 (by decide +kernel)))

theorem holds33_6 : Block.ok 8 data33_6 :=
  Block.pass (b := (Block.add (Block.part data34_7 541 3522) (Block.part data34_8 0 1222))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_7 541 3522 (by decide +kernel)) (Block.ok.part holds34_8 0 1222 (by decide +kernel)))

theorem holds33_5 : Block.ok 8 data33_5 :=
  Block.pass (b := (Block.add (Block.part data34_5 4000 63) (Block.add data34_6 (Block.part data34_7 0 541)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_5 4000 63 (by decide +kernel)) (Block.ok.add holds34_6 (Block.ok.part holds34_7 0 541 (by decide +kernel))))

theorem holds33_4 : Block.ok 8 data33_4 :=
  Block.pass (b := (Block.add (Block.part data34_4 3172 891) (Block.part data34_5 0 4000))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_4 3172 891 (by decide +kernel)) (Block.ok.part holds34_5 0 4000 (by decide +kernel)))

theorem holds33_3 : Block.ok 8 data33_3 :=
  Block.pass (b := (Block.add (Block.part data34_3 2452 1611) (Block.part data34_4 0 3172))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_3 2452 1611 (by decide +kernel)) (Block.ok.part holds34_4 0 3172 (by decide +kernel)))

theorem holds33_2 : Block.ok 8 data33_2 :=
  Block.pass (b := (Block.add (Block.part data34_2 1691 2372) (Block.part data34_3 0 2452))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_2 1691 2372 (by decide +kernel)) (Block.ok.part holds34_3 0 2452 (by decide +kernel)))

theorem holds33_1 : Block.ok 8 data33_1 :=
  Block.pass (b := (Block.add (Block.part data34_1 874 3189) (Block.part data34_2 0 1691))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_1 874 3189 (by decide +kernel)) (Block.ok.part holds34_2 0 1691 (by decide +kernel)))

theorem holds33_0 : Block.ok 8 data33_0 :=
  Block.pass (b := (Block.add data34_0 (Block.part data34_1 0 874))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds34_0 (Block.ok.part holds34_1 0 874 (by decide +kernel)))

theorem holds32_72 : Block.ok 8 data32_72 :=
  Block.pass (b := (Block.add (Block.part data33_83 3966 112) data33_84)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_83 3966 112 (by decide +kernel)) holds33_84)

theorem holds32_71 : Block.ok 8 data32_71 :=
  Block.pass (b := (Block.add (Block.part data33_82 3675 403) (Block.part data33_83 0 3966))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_82 3675 403 (by decide +kernel)) (Block.ok.part holds33_83 0 3966 (by decide +kernel)))

theorem holds32_70 : Block.ok 8 data32_70 :=
  Block.pass (b := (Block.add (Block.part data33_81 3241 837) (Block.part data33_82 0 3675))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_81 3241 837 (by decide +kernel)) (Block.ok.part holds33_82 0 3675 (by decide +kernel)))

theorem holds32_69 : Block.ok 8 data32_69 :=
  Block.pass (b := (Block.add (Block.part data33_80 2869 1209) (Block.part data33_81 0 3241))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_80 2869 1209 (by decide +kernel)) (Block.ok.part holds33_81 0 3241 (by decide +kernel)))

theorem holds32_68 : Block.ok 8 data32_68 :=
  Block.pass (b := (Block.add (Block.part data33_79 2389 1689) (Block.part data33_80 0 2869))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_79 2389 1689 (by decide +kernel)) (Block.ok.part holds33_80 0 2869 (by decide +kernel)))
