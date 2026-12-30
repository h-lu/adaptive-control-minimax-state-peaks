module

public import PeakReview.Proofs.Edge16S035.Part00006

/-! Terminal root 16. The kernel checks every transition on 163,433 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S035
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.part data21_2 717 2618)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 717 2618 (by decide +kernel))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 1785 1918) (Block.part data21_2 0 717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 1785 1918 (by decide +kernel)) (Block.ok.part holds21_2 0 717 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2896 807) (Block.part data21_1 0 1785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2896 807 (by decide +kernel)) (Block.ok.part holds21_1 0 1785 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2896)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2896 (by decide +kernel))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.part data20_12 489 3270)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_12 489 3270 (by decide +kernel))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_11 463 3296) (Block.part data20_12 0 489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 463 3296 (by decide +kernel)) (Block.ok.part holds20_12 0 489 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_10 681 3078) (Block.part data20_11 0 463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 681 3078 (by decide +kernel)) (Block.ok.part holds20_11 0 463 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_9 736 3023) (Block.part data20_10 0 681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 736 3023 (by decide +kernel)) (Block.ok.part holds20_10 0 681 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_8 845 2914) (Block.part data20_9 0 736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 845 2914 (by decide +kernel)) (Block.ok.part holds20_9 0 736 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_7 970 2789) (Block.part data20_8 0 845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 970 2789 (by decide +kernel)) (Block.ok.part holds20_8 0 845 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 1130 2629) (Block.part data20_7 0 970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1130 2629 (by decide +kernel)) (Block.ok.part holds20_7 0 970 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 1536 2223) (Block.part data20_6 0 1130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1536 2223 (by decide +kernel)) (Block.ok.part holds20_6 0 1130 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 1866 1893) (Block.part data20_5 0 1536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1866 1893 (by decide +kernel)) (Block.ok.part holds20_5 0 1536 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 2174 1585) (Block.part data20_4 0 1866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2174 1585 (by decide +kernel)) (Block.ok.part holds20_4 0 1866 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 2527 1232) (Block.part data20_3 0 2174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2527 1232 (by decide +kernel)) (Block.ok.part holds20_3 0 2174 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 2953 806) (Block.part data20_2 0 2527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 2953 806 (by decide +kernel)) (Block.ok.part holds20_2 0 2527 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3534 225) (Block.part data20_1 0 2953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3534 225 (by decide +kernel)) (Block.ok.part holds20_1 0 2953 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3534)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3534 (by decide +kernel))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.part data19_13 435 3512)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_13 435 3512 (by decide +kernel))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_12 858 3088) (Block.part data19_13 0 435))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 858 3088 (by decide +kernel)) (Block.ok.part holds19_13 0 435 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_11 1122 2824) (Block.part data19_12 0 858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1122 2824 (by decide +kernel)) (Block.ok.part holds19_12 0 858 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_10 1192 2754) (Block.part data19_11 0 1122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 1192 2754 (by decide +kernel)) (Block.ok.part holds19_11 0 1122 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_9 1418 2528) (Block.part data19_10 0 1192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 1418 2528 (by decide +kernel)) (Block.ok.part holds19_10 0 1192 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_8 1720 2226) (Block.part data19_9 0 1418))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 1720 2226 (by decide +kernel)) (Block.ok.part holds19_9 0 1418 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_7 2037 1909) (Block.part data19_8 0 1720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 2037 1909 (by decide +kernel)) (Block.ok.part holds19_8 0 1720 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_6 2243 1704) (Block.part data19_7 0 2037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 2243 1704 (by decide +kernel)) (Block.ok.part holds19_7 0 2037 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_5 2404 1542) (Block.part data19_6 0 2243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 2404 1542 (by decide +kernel)) (Block.ok.part holds19_6 0 2243 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 2534 1412) (Block.part data19_5 0 2404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 2534 1412 (by decide +kernel)) (Block.ok.part holds19_5 0 2404 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 2741 1205) (Block.part data19_4 0 2534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2741 1205 (by decide +kernel)) (Block.ok.part holds19_4 0 2534 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 3008 938) (Block.part data19_3 0 2741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3008 938 (by decide +kernel)) (Block.ok.part holds19_3 0 2741 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 3387 559) (Block.part data19_2 0 3008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3387 559 (by decide +kernel)) (Block.ok.part holds19_2 0 3008 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3738 208) (Block.part data19_1 0 3387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3738 208 (by decide +kernel)) (Block.ok.part holds19_1 0 3387 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3738)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3738 (by decide +kernel))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_13 3573 310) data18_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3573 310 (by decide +kernel)) holds18_14)

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_12 3463 420) (Block.part data18_13 0 3573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 3463 420 (by decide +kernel)) (Block.ok.part holds18_13 0 3573 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_11 3263 620) (Block.part data18_12 0 3463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 3263 620 (by decide +kernel)) (Block.ok.part holds18_12 0 3463 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_10 3159 724) (Block.part data18_11 0 3263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 3159 724 (by decide +kernel)) (Block.ok.part holds18_11 0 3263 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_9 3010 873) (Block.part data18_10 0 3159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3010 873 (by decide +kernel)) (Block.ok.part holds18_10 0 3159 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_8 2898 985) (Block.part data18_9 0 3010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2898 985 (by decide +kernel)) (Block.ok.part holds18_9 0 3010 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 2653 1230) (Block.part data18_8 0 2898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2653 1230 (by decide +kernel)) (Block.ok.part holds18_8 0 2898 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 2269 1614) (Block.part data18_7 0 2653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 2269 1614 (by decide +kernel)) (Block.ok.part holds18_7 0 2653 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 1871 2012) (Block.part data18_6 0 2269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 1871 2012 (by decide +kernel)) (Block.ok.part holds18_6 0 2269 (by decide +kernel)))
