module

public import PeakReview.Proofs.Face17.Part00069

/-! Terminal root 17. The kernel checks every transition on 156,312 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face17
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_17 : Block.ok 17 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_21 2674 834) data21_22)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 2674 834 (by decide +kernel)) holds21_22)

theorem holds20_16 : Block.ok 17 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_20 1805 1703) (Block.part data21_21 0 2674))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 1805 1703 (by decide +kernel)) (Block.ok.part holds21_21 0 2674 (by decide +kernel)))

theorem holds20_15 : Block.ok 17 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_19 1018 2490) (Block.part data21_20 0 1805))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 1018 2490 (by decide +kernel)) (Block.ok.part holds21_20 0 1805 (by decide +kernel)))

theorem holds20_14 : Block.ok 17 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_18 117 3391) (Block.part data21_19 0 1018))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 117 3391 (by decide +kernel)) (Block.ok.part holds21_19 0 1018 (by decide +kernel)))

theorem holds20_13 : Block.ok 17 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_16 2667 841) (Block.add data21_17 (Block.part data21_18 0 117)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 2667 841 (by decide +kernel)) (Block.ok.add holds21_17 (Block.ok.part holds21_18 0 117 (by decide +kernel))))

theorem holds20_12 : Block.ok 17 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_15 1732 1776) (Block.part data21_16 0 2667))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 1732 1776 (by decide +kernel)) (Block.ok.part holds21_16 0 2667 (by decide +kernel)))

theorem holds20_11 : Block.ok 17 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_14 685 2823) (Block.part data21_15 0 1732))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 685 2823 (by decide +kernel)) (Block.ok.part holds21_15 0 1732 (by decide +kernel)))

theorem holds20_10 : Block.ok 17 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_12 3131 377) (Block.add data21_13 (Block.part data21_14 0 685)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3131 377 (by decide +kernel)) (Block.ok.add holds21_13 (Block.ok.part holds21_14 0 685 (by decide +kernel))))

theorem holds20_9 : Block.ok 17 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_11 2023 1486) (Block.part data21_12 0 3131))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2023 1486 (by decide +kernel)) (Block.ok.part holds21_12 0 3131 (by decide +kernel)))

theorem holds20_8 : Block.ok 17 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_10 863 2645) (Block.part data21_11 0 2023))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 863 2645 (by decide +kernel)) (Block.ok.part holds21_11 0 2023 (by decide +kernel)))

theorem holds20_7 : Block.ok 17 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_8 3079 429) (Block.add data21_9 (Block.part data21_10 0 863)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3079 429 (by decide +kernel)) (Block.ok.add holds21_9 (Block.ok.part holds21_10 0 863 (by decide +kernel))))

theorem holds20_6 : Block.ok 17 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_7 2026 1482) (Block.part data21_8 0 3079))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 2026 1482 (by decide +kernel)) (Block.ok.part holds21_8 0 3079 (by decide +kernel)))

theorem holds20_5 : Block.ok 17 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_6 1155 2353) (Block.part data21_7 0 2026))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1155 2353 (by decide +kernel)) (Block.ok.part holds21_7 0 2026 (by decide +kernel)))

theorem holds20_4 : Block.ok 17 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_5 352 3157) (Block.part data21_6 0 1155))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 352 3157 (by decide +kernel)) (Block.ok.part holds21_6 0 1155 (by decide +kernel)))

theorem holds20_3 : Block.ok 17 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_3 2855 653) (Block.add data21_4 (Block.part data21_5 0 352)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2855 653 (by decide +kernel)) (Block.ok.add holds21_4 (Block.ok.part holds21_5 0 352 (by decide +kernel))))

theorem holds20_2 : Block.ok 17 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_2 1882 1626) (Block.part data21_3 0 2855))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1882 1626 (by decide +kernel)) (Block.ok.part holds21_3 0 2855 (by decide +kernel)))

theorem holds20_1 : Block.ok 17 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 1004 2504) (Block.part data21_2 0 1882))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 1004 2504 (by decide +kernel)) (Block.ok.part holds21_2 0 1882 (by decide +kernel)))

theorem holds20_0 : Block.ok 17 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 1004))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 1004 (by decide +kernel)))

theorem holds19_12 : Block.ok 17 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_16 2621 910) data20_17)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 2621 910 (by decide +kernel)) holds20_17)

theorem holds19_11 : Block.ok 17 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_15 1475 2055) (Block.part data20_16 0 2621))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 1475 2055 (by decide +kernel)) (Block.ok.part holds20_16 0 2621 (by decide +kernel)))

theorem holds19_10 : Block.ok 17 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_14 401 3130) (Block.part data20_15 0 1475))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 401 3130 (by decide +kernel)) (Block.ok.part holds20_15 0 1475 (by decide +kernel)))

theorem holds19_9 : Block.ok 17 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_12 2697 833) (Block.add data20_13 (Block.part data20_14 0 401)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2697 833 (by decide +kernel)) (Block.ok.add holds20_13 (Block.ok.part holds20_14 0 401 (by decide +kernel))))

theorem holds19_8 : Block.ok 17 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_11 1544 1987) (Block.part data20_12 0 2697))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1544 1987 (by decide +kernel)) (Block.ok.part holds20_12 0 2697 (by decide +kernel)))

theorem holds19_7 : Block.ok 17 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_10 229 3302) (Block.part data20_11 0 1544))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 229 3302 (by decide +kernel)) (Block.ok.part holds20_11 0 1544 (by decide +kernel)))

theorem holds19_6 : Block.ok 17 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_8 2231 1300) (Block.add data20_9 (Block.part data20_10 0 229)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2231 1300 (by decide +kernel)) (Block.ok.add holds20_9 (Block.ok.part holds20_10 0 229 (by decide +kernel))))

theorem holds19_5 : Block.ok 17 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_7 686 2845) (Block.part data20_8 0 2231))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 686 2845 (by decide +kernel)) (Block.ok.part holds20_8 0 2231 (by decide +kernel)))

theorem holds19_4 : Block.ok 17 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_5 2716 815) (Block.add data20_6 (Block.part data20_7 0 686)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2716 815 (by decide +kernel)) (Block.ok.add holds20_6 (Block.ok.part holds20_7 0 686 (by decide +kernel))))

theorem holds19_3 : Block.ok 17 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_4 1317 2214) (Block.part data20_5 0 2716))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1317 2214 (by decide +kernel)) (Block.ok.part holds20_5 0 2716 (by decide +kernel)))

theorem holds19_2 : Block.ok 17 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 3311 220) (Block.add data20_3 (Block.part data20_4 0 1317)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 3311 220 (by decide +kernel)) (Block.ok.add holds20_3 (Block.ok.part holds20_4 0 1317 (by decide +kernel))))

theorem holds19_1 : Block.ok 17 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 1678 1853) (Block.part data20_2 0 3311))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1678 1853 (by decide +kernel)) (Block.ok.part holds20_2 0 3311 (by decide +kernel)))

theorem holds19_0 : Block.ok 17 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 1678))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 1678 (by decide +kernel)))

theorem holds18_8 : Block.ok 17 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_11 1989 1459) data19_12)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1989 1459 (by decide +kernel)) holds19_12)

theorem holds18_7 : Block.ok 17 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_10 345 3103) (Block.part data19_11 0 1989))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 345 3103 (by decide +kernel)) (Block.ok.part holds19_11 0 1989 (by decide +kernel)))

theorem holds18_6 : Block.ok 17 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_8 1879 1569) (Block.add data19_9 (Block.part data19_10 0 345)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 1879 1569 (by decide +kernel)) (Block.ok.add holds19_9 (Block.ok.part holds19_10 0 345 (by decide +kernel))))

theorem holds18_5 : Block.ok 17 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_7 435 3013) (Block.part data19_8 0 1879))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 435 3013 (by decide +kernel)) (Block.ok.part holds19_8 0 1879 (by decide +kernel)))

theorem holds18_4 : Block.ok 17 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_5 2381 1067) (Block.add data19_6 (Block.part data19_7 0 435)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 2381 1067 (by decide +kernel)) (Block.ok.add holds19_6 (Block.ok.part holds19_7 0 435 (by decide +kernel))))

theorem holds18_3 : Block.ok 17 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_4 900 2548) (Block.part data19_5 0 2381))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 900 2548 (by decide +kernel)) (Block.ok.part holds19_5 0 2381 (by decide +kernel)))

theorem holds18_2 : Block.ok 17 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 2909 539) (Block.add data19_3 (Block.part data19_4 0 900)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2909 539 (by decide +kernel)) (Block.ok.add holds19_3 (Block.ok.part holds19_4 0 900 (by decide +kernel))))

theorem holds18_1 : Block.ok 17 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 1497 1951) (Block.part data19_2 0 2909))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1497 1951 (by decide +kernel)) (Block.ok.part holds19_2 0 2909 (by decide +kernel)))

theorem holds18_0 : Block.ok 17 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 1497))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 1497 (by decide +kernel)))

theorem holds17_5 : Block.ok 17 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_7 1722 1557) data18_8)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1722 1557 (by decide +kernel)) holds18_8)

theorem holds17_4 : Block.ok 17 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_6 143 3136) (Block.part data18_7 0 1722))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 143 3136 (by decide +kernel)) (Block.ok.part holds18_7 0 1722 (by decide +kernel)))

theorem holds17_3 : Block.ok 17 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_4 1744 1536) (Block.add data18_5 (Block.part data18_6 0 143)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 1744 1536 (by decide +kernel)) (Block.ok.add holds18_5 (Block.ok.part holds18_6 0 143 (by decide +kernel))))

theorem holds17_2 : Block.ok 17 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 3273 6) (Block.add data18_3 (Block.part data18_4 0 1744)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 3273 6 (by decide +kernel)) (Block.ok.add holds18_3 (Block.ok.part holds18_4 0 1744 (by decide +kernel))))

theorem holds17_1 : Block.ok 17 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1679 1600) (Block.part data18_2 0 3273))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1679 1600 (by decide +kernel)) (Block.ok.part holds18_2 0 3273 (by decide +kernel)))

theorem holds17_0 : Block.ok 17 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1679))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1679 (by decide +kernel)))
