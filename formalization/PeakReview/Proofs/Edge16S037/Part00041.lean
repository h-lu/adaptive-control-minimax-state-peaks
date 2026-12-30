module

public import PeakReview.Proofs.Edge16S037.Part00034

/-! Terminal root 16. The kernel checks every transition on 166,720 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S037
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.part data20_20 106 3899)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_20 106 3899 (by decide +kernel))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_19 79 3943) (Block.part data20_20 0 106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 79 3943 (by decide +kernel)) (Block.ok.part holds20_20 0 106 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_18 149 3872) (Block.part data20_19 0 79))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 149 3872 (by decide +kernel)) (Block.ok.part holds20_19 0 79 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_17 239 3782) (Block.part data20_18 0 149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 239 3782 (by decide +kernel)) (Block.ok.part holds20_18 0 149 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_16 349 3673) (Block.part data20_17 0 239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 349 3673 (by decide +kernel)) (Block.ok.part holds20_17 0 239 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_15 416 3605) (Block.part data20_16 0 349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 416 3605 (by decide +kernel)) (Block.ok.part holds20_16 0 349 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_14 481 3541) (Block.part data20_15 0 416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 481 3541 (by decide +kernel)) (Block.ok.part holds20_15 0 416 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_13 516 3505) (Block.part data20_14 0 481))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 516 3505 (by decide +kernel)) (Block.ok.part holds20_14 0 481 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_12 687 3335) (Block.part data20_13 0 516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 687 3335 (by decide +kernel)) (Block.ok.part holds20_13 0 516 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_11 874 3147) (Block.part data20_12 0 687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 874 3147 (by decide +kernel)) (Block.ok.part holds20_12 0 687 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_10 960 3062) (Block.part data20_11 0 874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 960 3062 (by decide +kernel)) (Block.ok.part holds20_11 0 874 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_9 826 3195) (Block.part data20_10 0 960))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 826 3195 (by decide +kernel)) (Block.ok.part holds20_10 0 960 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_8 786 3236) (Block.part data20_9 0 826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 786 3236 (by decide +kernel)) (Block.ok.part holds20_9 0 826 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_7 1001 3020) (Block.part data20_8 0 786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1001 3020 (by decide +kernel)) (Block.ok.part holds20_8 0 786 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 1301 2721) (Block.part data20_7 0 1001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1301 2721 (by decide +kernel)) (Block.ok.part holds20_7 0 1001 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 1617 2404) (Block.part data20_6 0 1301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1617 2404 (by decide +kernel)) (Block.ok.part holds20_6 0 1301 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 2016 2006) (Block.part data20_5 0 1617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 2016 2006 (by decide +kernel)) (Block.ok.part holds20_5 0 1617 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 2286 1735) (Block.part data20_4 0 2016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2286 1735 (by decide +kernel)) (Block.ok.part holds20_4 0 2016 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 2463 1559) (Block.part data20_3 0 2286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2463 1559 (by decide +kernel)) (Block.ok.part holds20_3 0 2286 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 2760 1261) (Block.part data20_2 0 2463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 2760 1261 (by decide +kernel)) (Block.ok.part holds20_2 0 2463 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3260 761) (Block.part data20_1 0 2760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3260 761 (by decide +kernel)) (Block.ok.part holds20_1 0 2760 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3260)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3260 (by decide +kernel))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_34 3852 157) data19_35)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 3852 157 (by decide +kernel)) holds19_35)

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_33 3698 311) (Block.part data19_34 0 3852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 3698 311 (by decide +kernel)) (Block.ok.part holds19_34 0 3852 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_32 3427 582) (Block.part data19_33 0 3698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 3427 582 (by decide +kernel)) (Block.ok.part holds19_33 0 3698 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_31 3075 934) (Block.part data19_32 0 3427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 3075 934 (by decide +kernel)) (Block.ok.part holds19_32 0 3427 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_30 2660 1349) (Block.part data19_31 0 3075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 2660 1349 (by decide +kernel)) (Block.ok.part holds19_31 0 3075 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_29 2247 1763) (Block.part data19_30 0 2660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 2247 1763 (by decide +kernel)) (Block.ok.part holds19_30 0 2660 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_28 2058 1951) (Block.part data19_29 0 2247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 2058 1951 (by decide +kernel)) (Block.ok.part holds19_29 0 2247 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_27 1873 2136) (Block.part data19_28 0 2058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 1873 2136 (by decide +kernel)) (Block.ok.part holds19_28 0 2058 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_26 1677 2332) (Block.part data19_27 0 1873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 1677 2332 (by decide +kernel)) (Block.ok.part holds19_27 0 1873 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_25 1565 2444) (Block.part data19_26 0 1677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 1565 2444 (by decide +kernel)) (Block.ok.part holds19_26 0 1677 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_24 1518 2491) (Block.part data19_25 0 1565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 1518 2491 (by decide +kernel)) (Block.ok.part holds19_25 0 1565 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_23 1387 2623) (Block.part data19_24 0 1518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 1387 2623 (by decide +kernel)) (Block.ok.part holds19_24 0 1518 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_22 1342 2667) (Block.part data19_23 0 1387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 1342 2667 (by decide +kernel)) (Block.ok.part holds19_23 0 1387 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_21 1330 2679) (Block.part data19_22 0 1342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 1330 2679 (by decide +kernel)) (Block.ok.part holds19_22 0 1342 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_20 1256 2753) (Block.part data19_21 0 1330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 1256 2753 (by decide +kernel)) (Block.ok.part holds19_21 0 1330 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_19 1146 2863) (Block.part data19_20 0 1256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1146 2863 (by decide +kernel)) (Block.ok.part holds19_20 0 1256 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_18 1080 2929) (Block.part data19_19 0 1146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 1080 2929 (by decide +kernel)) (Block.ok.part holds19_19 0 1146 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_17 1001 3009) (Block.part data19_18 0 1080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 1001 3009 (by decide +kernel)) (Block.ok.part holds19_18 0 1080 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_16 916 3093) (Block.part data19_17 0 1001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 916 3093 (by decide +kernel)) (Block.ok.part holds19_17 0 1001 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_15 730 3279) (Block.part data19_16 0 916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 730 3279 (by decide +kernel)) (Block.ok.part holds19_16 0 916 (by decide +kernel)))
