module

public import PeakReview.Proofs.Edge16S101S005.Part00020

/-! Terminal root 16. The kernel checks every transition on 161,987 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 3247 702) (Block.part data6_5 0 3930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3247 702 (by decide +kernel)) (Block.ok.part holds6_5 0 3930 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 2459 1491) (Block.part data6_4 0 3247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2459 1491 (by decide +kernel)) (Block.ok.part holds6_4 0 3247 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 1648 2302) (Block.part data6_3 0 2459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1648 2302 (by decide +kernel)) (Block.ok.part holds6_3 0 2459 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 846 3104) (Block.part data6_2 0 1648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 846 3104 (by decide +kernel)) (Block.ok.part holds6_2 0 1648 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 846 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_19 2864 1009) data5_20)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 2864 1009 (by decide +kernel)) holds5_20)

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_18 2090 1782) (Block.part data5_19 0 2864))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 2090 1782 (by decide +kernel)) (Block.ok.part holds5_19 0 2864 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_17 1529 2344) (Block.part data5_18 0 2090))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 1529 2344 (by decide +kernel)) (Block.ok.part holds5_18 0 2090 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_16 693 3180) (Block.part data5_17 0 1529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 693 3180 (by decide +kernel)) (Block.ok.part holds5_17 0 1529 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_14 3846 27) (Block.add data5_15 (Block.part data5_16 0 693)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 3846 27 (by decide +kernel)) (Block.ok.add holds5_15 (Block.ok.part holds5_16 0 693 (by decide +kernel))))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_13 2981 892) (Block.part data5_14 0 3846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 2981 892 (by decide +kernel)) (Block.ok.part holds5_14 0 3846 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_12 2099 1773) (Block.part data5_13 0 2981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 2099 1773 (by decide +kernel)) (Block.ok.part holds5_13 0 2981 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_11 1201 2672) (Block.part data5_12 0 2099))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 1201 2672 (by decide +kernel)) (Block.ok.part holds5_12 0 2099 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_10 502 3371) (Block.part data5_11 0 1201))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 502 3371 (by decide +kernel)) (Block.ok.part holds5_11 0 1201 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_8 3700 173) (Block.add data5_9 (Block.part data5_10 0 502)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 3700 173 (by decide +kernel)) (Block.ok.add holds5_9 (Block.ok.part holds5_10 0 502 (by decide +kernel))))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_7 3250 623) (Block.part data5_8 0 3700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 3250 623 (by decide +kernel)) (Block.ok.part holds5_8 0 3700 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_6 2826 1046) (Block.part data5_7 0 3250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 2826 1046 (by decide +kernel)) (Block.ok.part holds5_7 0 3250 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_5 2330 1543) (Block.part data5_6 0 2826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 2330 1543 (by decide +kernel)) (Block.ok.part holds5_6 0 2826 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 2006 1867) (Block.part data5_5 0 2330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2006 1867 (by decide +kernel)) (Block.ok.part holds5_5 0 2330 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 1537 2335) (Block.part data5_4 0 2006))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1537 2335 (by decide +kernel)) (Block.ok.part holds5_4 0 2006 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 1016 2857) (Block.part data5_3 0 1537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1016 2857 (by decide +kernel)) (Block.ok.part holds5_3 0 1537 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 500 3373) (Block.part data5_2 0 1016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 500 3373 (by decide +kernel)) (Block.ok.part holds5_2 0 1016 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 500 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_16 3279 577) data4_17)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 3279 577 (by decide +kernel)) holds4_17)

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_15 2869 987) (Block.part data4_16 0 3279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 2869 987 (by decide +kernel)) (Block.ok.part holds4_16 0 3279 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_14 2439 1418) (Block.part data4_15 0 2869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 2439 1418 (by decide +kernel)) (Block.ok.part holds4_15 0 2869 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_13 1834 2022) (Block.part data4_14 0 2439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 1834 2022 (by decide +kernel)) (Block.ok.part holds4_14 0 2439 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_12 1162 2694) (Block.part data4_13 0 1834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 1162 2694 (by decide +kernel)) (Block.ok.part holds4_13 0 1834 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_11 426 3431) (Block.part data4_12 0 1162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 426 3431 (by decide +kernel)) (Block.ok.part holds4_12 0 1162 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_9 3704 152) (Block.add data4_10 (Block.part data4_11 0 426)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 3704 152 (by decide +kernel)) (Block.ok.add holds4_10 (Block.ok.part holds4_11 0 426 (by decide +kernel))))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_8 3170 687) (Block.part data4_9 0 3704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 3170 687 (by decide +kernel)) (Block.ok.part holds4_9 0 3704 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_7 2821 1035) (Block.part data4_8 0 3170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2821 1035 (by decide +kernel)) (Block.ok.part holds4_8 0 3170 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_6 2492 1364) (Block.part data4_7 0 2821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 2492 1364 (by decide +kernel)) (Block.ok.part holds4_7 0 2821 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_5 2196 1661) (Block.part data4_6 0 2492))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 2196 1661 (by decide +kernel)) (Block.ok.part holds4_6 0 2492 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 1883 1973) (Block.part data4_5 0 2196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 1883 1973 (by decide +kernel)) (Block.ok.part holds4_5 0 2196 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 1491 2365) (Block.part data4_4 0 1883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 1491 2365 (by decide +kernel)) (Block.ok.part holds4_4 0 1883 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 1063 2794) (Block.part data4_3 0 1491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1063 2794 (by decide +kernel)) (Block.ok.part holds4_3 0 1491 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 477 3379) (Block.part data4_2 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 477 3379 (by decide +kernel)) (Block.ok.part holds4_2 0 1063 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 477 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_14 3145 693) data3_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 3145 693 (by decide +kernel)) holds3_15)

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_13 2529 1310) (Block.part data3_14 0 3145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 2529 1310 (by decide +kernel)) (Block.ok.part holds3_14 0 3145 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_12 1861 1977) (Block.part data3_13 0 2529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 1861 1977 (by decide +kernel)) (Block.ok.part holds3_13 0 2529 (by decide +kernel)))
