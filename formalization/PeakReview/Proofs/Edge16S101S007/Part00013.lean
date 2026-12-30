module

public import PeakReview.Proofs.Edge16S101S007.Part00006

/-! Terminal root 16. The kernel checks every transition on 165,379 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.part data11_4 1036 2659)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 1036 2659 (by decide +kernel))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_3 2416 1465) (Block.part data11_4 0 1036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 2416 1465 (by decide +kernel)) (Block.ok.part holds11_4 0 1036 (by decide +kernel)))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_2 3829 53) (Block.part data11_3 0 2416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 3829 53 (by decide +kernel)) (Block.ok.part holds11_3 0 2416 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_2 1672 2157)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 1672 2157 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 3267 614) (Block.part data11_2 0 1672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3267 614 (by decide +kernel)) (Block.ok.part holds11_2 0 1672 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 756 2511)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 756 2511 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 2093 1788) (Block.part data11_1 0 756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2093 1788 (by decide +kernel)) (Block.ok.part holds11_1 0 756 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 2093)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 2093 (by decide +kernel))

theorem holds9_29 : Block.ok 16 data9_29 :=
  Block.pass (b := (Block.part data10_20 1178 2852)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_20 1178 2852 (by decide +kernel))

theorem holds9_28 : Block.ok 16 data9_28 :=
  Block.pass (b := (Block.add (Block.part data10_19 2327 1703) (Block.part data10_20 0 1178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_19 2327 1703 (by decide +kernel)) (Block.ok.part holds10_20 0 1178 (by decide +kernel)))

theorem holds9_27 : Block.ok 16 data9_27 :=
  Block.pass (b := (Block.add (Block.part data10_18 3612 418) (Block.part data10_19 0 2327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_18 3612 418 (by decide +kernel)) (Block.ok.part holds10_19 0 2327 (by decide +kernel)))

theorem holds9_26 : Block.ok 16 data9_26 :=
  Block.pass (b := (Block.part data10_18 866 2746)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_18 866 2746 (by decide +kernel))

theorem holds9_25 : Block.ok 16 data9_25 :=
  Block.pass (b := (Block.add (Block.part data10_17 2332 1698) (Block.part data10_18 0 866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_17 2332 1698 (by decide +kernel)) (Block.ok.part holds10_18 0 866 (by decide +kernel)))

theorem holds9_24 : Block.ok 16 data9_24 :=
  Block.pass (b := (Block.add (Block.part data10_16 3848 182) (Block.part data10_17 0 2332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_16 3848 182 (by decide +kernel)) (Block.ok.part holds10_17 0 2332 (by decide +kernel)))

theorem holds9_23 : Block.ok 16 data9_23 :=
  Block.pass (b := (Block.part data10_16 1240 2608)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_16 1240 2608 (by decide +kernel))

theorem holds9_22 : Block.ok 16 data9_22 :=
  Block.pass (b := (Block.add (Block.part data10_15 2748 1282) (Block.part data10_16 0 1240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 2748 1282 (by decide +kernel)) (Block.ok.part holds10_16 0 1240 (by decide +kernel)))

theorem holds9_21 : Block.ok 16 data9_21 :=
  Block.pass (b := (Block.part data10_15 281 2467)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_15 281 2467 (by decide +kernel))

theorem holds9_20 : Block.ok 16 data9_20 :=
  Block.pass (b := (Block.add (Block.part data10_14 1837 2193) (Block.part data10_15 0 281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 1837 2193 (by decide +kernel)) (Block.ok.part holds10_15 0 281 (by decide +kernel)))

theorem holds9_19 : Block.ok 16 data9_19 :=
  Block.pass (b := (Block.add (Block.part data10_13 3325 705) (Block.part data10_14 0 1837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 3325 705 (by decide +kernel)) (Block.ok.part holds10_14 0 1837 (by decide +kernel)))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.part data10_13 354 2971)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_13 354 2971 (by decide +kernel))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.add (Block.part data10_12 1268 2762) (Block.part data10_13 0 354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 1268 2762 (by decide +kernel)) (Block.ok.part holds10_13 0 354 (by decide +kernel)))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_11 2111 1919) (Block.part data10_12 0 1268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 2111 1919 (by decide +kernel)) (Block.ok.part holds10_12 0 1268 (by decide +kernel)))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_10 2834 1195) (Block.part data10_11 0 2111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 2834 1195 (by decide +kernel)) (Block.ok.part holds10_11 0 2111 (by decide +kernel)))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_9 3534 496) (Block.part data10_10 0 2834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 3534 496 (by decide +kernel)) (Block.ok.part holds10_10 0 2834 (by decide +kernel)))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.part data10_9 216 3318)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_9 216 3318 (by decide +kernel))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_8 912 3118) (Block.part data10_9 0 216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 912 3118 (by decide +kernel)) (Block.ok.part holds10_9 0 216 (by decide +kernel)))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_7 1619 2411) (Block.part data10_8 0 912))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 1619 2411 (by decide +kernel)) (Block.ok.part holds10_8 0 912 (by decide +kernel)))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_6 2523 1507) (Block.part data10_7 0 1619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 2523 1507 (by decide +kernel)) (Block.ok.part holds10_7 0 1619 (by decide +kernel)))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_5 3632 398) (Block.part data10_6 0 2523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 3632 398 (by decide +kernel)) (Block.ok.part holds10_6 0 2523 (by decide +kernel)))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.part data10_5 752 2880)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 752 2880 (by decide +kernel))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_4 1959 2071) (Block.part data10_5 0 752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 1959 2071 (by decide +kernel)) (Block.ok.part holds10_5 0 752 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_3 3289 741) (Block.part data10_4 0 1959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3289 741 (by decide +kernel)) (Block.ok.part holds10_4 0 1959 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.part data10_3 683 2606)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 683 2606 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_2 2019 2011) (Block.part data10_3 0 683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2019 2011 (by decide +kernel)) (Block.ok.part holds10_3 0 683 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_1 3356 674) (Block.part data10_2 0 2019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3356 674 (by decide +kernel)) (Block.ok.part holds10_2 0 2019 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.part data10_1 554 2802)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 554 2802 (by decide +kernel))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 2120 1909) (Block.part data10_1 0 554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2120 1909 (by decide +kernel)) (Block.ok.part holds10_1 0 554 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2120)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2120 (by decide +kernel))

theorem holds8_34 : Block.ok 16 data8_34 :=
  Block.pass (b := (Block.part data9_29 385 3530)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_29 385 3530 (by decide +kernel))

theorem holds8_33 : Block.ok 16 data8_33 :=
  Block.pass (b := (Block.add (Block.part data9_28 821 3094) (Block.part data9_29 0 385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_28 821 3094 (by decide +kernel)) (Block.ok.part holds9_29 0 385 (by decide +kernel)))

theorem holds8_32 : Block.ok 16 data8_32 :=
  Block.pass (b := (Block.add (Block.part data9_27 1281 2633) (Block.part data9_28 0 821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_27 1281 2633 (by decide +kernel)) (Block.ok.part holds9_28 0 821 (by decide +kernel)))

theorem holds8_31 : Block.ok 16 data8_31 :=
  Block.pass (b := (Block.add (Block.part data9_26 1616 2299) (Block.part data9_27 0 1281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_26 1616 2299 (by decide +kernel)) (Block.ok.part holds9_27 0 1281 (by decide +kernel)))
