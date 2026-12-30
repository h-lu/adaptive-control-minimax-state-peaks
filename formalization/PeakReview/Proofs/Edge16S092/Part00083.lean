module

public import PeakReview.Proofs.Edge16S092.Part00076

/-! Terminal root 16. The kernel checks every transition on 165,448 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 2599 1344) (Block.add data17_20 (Block.part data17_21 0 112)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 2599 1344 (by decide +kernel)) (Block.ok.add holds17_20 (Block.ok.part holds17_21 0 112 (by decide +kernel))))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_18 1128 2815) (Block.part data17_19 0 2599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 1128 2815 (by decide +kernel)) (Block.ok.part holds17_19 0 2599 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_16 3525 418) (Block.add data17_17 (Block.part data17_18 0 1128)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 3525 418 (by decide +kernel)) (Block.ok.add holds17_17 (Block.ok.part holds17_18 0 1128 (by decide +kernel))))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 1957 1985) (Block.part data17_16 0 3525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 1957 1985 (by decide +kernel)) (Block.ok.part holds17_16 0 3525 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 487 3456) (Block.part data17_15 0 1957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 487 3456 (by decide +kernel)) (Block.ok.part holds17_15 0 1957 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 3107 836) (Block.add data17_13 (Block.part data17_14 0 487)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3107 836 (by decide +kernel)) (Block.ok.add holds17_13 (Block.ok.part holds17_14 0 487 (by decide +kernel))))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 1671 2272) (Block.part data17_12 0 3107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 1671 2272 (by decide +kernel)) (Block.ok.part holds17_12 0 3107 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 400 3543) (Block.part data17_11 0 1671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 400 3543 (by decide +kernel)) (Block.ok.part holds17_11 0 1671 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 3084 859) (Block.add data17_9 (Block.part data17_10 0 400)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 3084 859 (by decide +kernel)) (Block.ok.add holds17_9 (Block.ok.part holds17_10 0 400 (by decide +kernel))))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 1763 2179) (Block.part data17_8 0 3084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1763 2179 (by decide +kernel)) (Block.ok.part holds17_8 0 3084 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 636 3307) (Block.part data17_7 0 1763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 636 3307 (by decide +kernel)) (Block.ok.part holds17_7 0 1763 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 3579 364) (Block.add data17_5 (Block.part data17_6 0 636)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 3579 364 (by decide +kernel)) (Block.ok.add holds17_5 (Block.ok.part holds17_6 0 636 (by decide +kernel))))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 2593 1350) (Block.part data17_4 0 3579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 2593 1350 (by decide +kernel)) (Block.ok.part holds17_4 0 3579 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 1649 2294) (Block.part data17_3 0 2593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 1649 2294 (by decide +kernel)) (Block.ok.part holds17_3 0 2593 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 761 3182) (Block.part data17_2 0 1649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 761 3182 (by decide +kernel)) (Block.ok.part holds17_2 0 1649 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 761 (by decide +kernel)))

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_26 2377 1643) data16_27)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 2377 1643 (by decide +kernel)) holds16_27)

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_25 778 3242) (Block.part data16_26 0 2377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 778 3242 (by decide +kernel)) (Block.ok.part holds16_26 0 2377 (by decide +kernel)))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_23 3201 820) (Block.add data16_24 (Block.part data16_25 0 778)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 3201 820 (by decide +kernel)) (Block.ok.add holds16_24 (Block.ok.part holds16_25 0 778 (by decide +kernel))))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_22 1655 2365) (Block.part data16_23 0 3201))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 1655 2365 (by decide +kernel)) (Block.ok.part holds16_23 0 3201 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_21 111 3909) (Block.part data16_22 0 1655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 111 3909 (by decide +kernel)) (Block.ok.part holds16_22 0 1655 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_19 2695 1325) (Block.add data16_20 (Block.part data16_21 0 111)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 2695 1325 (by decide +kernel)) (Block.ok.add holds16_20 (Block.ok.part holds16_21 0 111 (by decide +kernel))))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_18 1088 2933) (Block.part data16_19 0 2695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 1088 2933 (by decide +kernel)) (Block.ok.part holds16_19 0 2695 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_16 3630 390) (Block.add data16_17 (Block.part data16_18 0 1088)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 3630 390 (by decide +kernel)) (Block.ok.add holds16_17 (Block.ok.part holds16_18 0 1088 (by decide +kernel))))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_15 2217 1803) (Block.part data16_16 0 3630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 2217 1803 (by decide +kernel)) (Block.ok.part holds16_16 0 3630 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_14 874 3146) (Block.part data16_15 0 2217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 874 3146 (by decide +kernel)) (Block.ok.part holds16_15 0 2217 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_12 3403 617) (Block.add data16_13 (Block.part data16_14 0 874)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 3403 617 (by decide +kernel)) (Block.ok.add holds16_13 (Block.ok.part holds16_14 0 874 (by decide +kernel))))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_11 2069 1951) (Block.part data16_12 0 3403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 2069 1951 (by decide +kernel)) (Block.ok.part holds16_12 0 3403 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 768 3252) (Block.part data16_11 0 2069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 768 3252 (by decide +kernel)) (Block.ok.part holds16_11 0 2069 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_8 3372 648) (Block.add data16_9 (Block.part data16_10 0 768)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 3372 648 (by decide +kernel)) (Block.ok.add holds16_9 (Block.ok.part holds16_10 0 768 (by decide +kernel))))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 2111 1909) (Block.part data16_8 0 3372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 2111 1909 (by decide +kernel)) (Block.ok.part holds16_8 0 3372 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 984 3036) (Block.part data16_7 0 2111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 984 3036 (by decide +kernel)) (Block.ok.part holds16_7 0 2111 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 3868 153) (Block.add data16_5 (Block.part data16_6 0 984)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 3868 153 (by decide +kernel)) (Block.ok.add holds16_5 (Block.ok.part holds16_6 0 984 (by decide +kernel))))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 2856 1164) (Block.part data16_4 0 3868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 2856 1164 (by decide +kernel)) (Block.ok.part holds16_4 0 3868 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 1831 2189) (Block.part data16_3 0 2856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 1831 2189 (by decide +kernel)) (Block.ok.part holds16_3 0 2856 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 848 3172) (Block.part data16_2 0 1831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 848 3172 (by decide +kernel)) (Block.ok.part holds16_2 0 1831 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 848 (by decide +kernel)))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_19 1981 1899) data15_20)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 1981 1899 (by decide +kernel)) holds15_20)

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_18 189 3691) (Block.part data15_19 0 1981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 189 3691 (by decide +kernel)) (Block.ok.part holds15_19 0 1981 (by decide +kernel)))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_16 2263 1616) (Block.add data15_17 (Block.part data15_18 0 189)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 2263 1616 (by decide +kernel)) (Block.ok.add holds15_17 (Block.ok.part holds15_18 0 189 (by decide +kernel))))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_15 557 3323) (Block.part data15_16 0 2263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 557 3323 (by decide +kernel)) (Block.ok.part holds15_16 0 2263 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_13 2648 1232) (Block.add data15_14 (Block.part data15_15 0 557)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 2648 1232 (by decide +kernel)) (Block.ok.add holds15_14 (Block.ok.part holds15_15 0 557 (by decide +kernel))))
