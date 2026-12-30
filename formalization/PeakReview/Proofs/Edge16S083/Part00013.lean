module

public import PeakReview.Proofs.Edge16S083.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,073 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S083
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_11 3327 548) (Block.part data21_12 0 1646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 3327 548 (by decide +kernel)) (Block.ok.part holds21_12 0 1646 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.part data21_11 1147 2180)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_11 1147 2180 (by decide +kernel))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_10 2856 1019) (Block.part data21_11 0 1147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2856 1019 (by decide +kernel)) (Block.ok.part holds21_11 0 1147 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.part data21_10 706 2150)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_10 706 2150 (by decide +kernel))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_9 2401 1473) (Block.part data21_10 0 706))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2401 1473 (by decide +kernel)) (Block.ok.part holds21_10 0 706 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.part data21_9 70 2331)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_9 70 2331 (by decide +kernel))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_8 1467 2408) (Block.part data21_9 0 70))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1467 2408 (by decide +kernel)) (Block.ok.part holds21_9 0 70 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_7 2714 1160) (Block.part data21_8 0 1467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 2714 1160 (by decide +kernel)) (Block.ok.part holds21_8 0 1467 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.part data21_7 158 2556)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_7 158 2556 (by decide +kernel))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_6 1388 2487) (Block.part data21_7 0 158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1388 2487 (by decide +kernel)) (Block.ok.part holds21_7 0 158 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_5 2531 1344) (Block.part data21_6 0 1388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2531 1344 (by decide +kernel)) (Block.ok.part holds21_6 0 1388 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 3554 320) (Block.part data21_5 0 2531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3554 320 (by decide +kernel)) (Block.ok.part holds21_5 0 2531 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.part data21_4 606 2948)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_4 606 2948 (by decide +kernel))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 1507 2368) (Block.part data21_4 0 606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1507 2368 (by decide +kernel)) (Block.ok.part holds21_4 0 606 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 2302 1572) (Block.part data21_3 0 1507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2302 1572 (by decide +kernel)) (Block.ok.part holds21_3 0 1507 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2947 928) (Block.part data21_2 0 2302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2947 928 (by decide +kernel)) (Block.ok.part holds21_2 0 2302 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3559 315) (Block.part data21_1 0 2947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3559 315 (by decide +kernel)) (Block.ok.part holds21_1 0 2947 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3559)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3559 (by decide +kernel))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.part data20_25 1158 2865)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_25 1158 2865 (by decide +kernel))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_24 2177 1845) (Block.part data20_25 0 1158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 2177 1845 (by decide +kernel)) (Block.ok.part holds20_25 0 1158 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_23 3125 897) (Block.part data20_24 0 2177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 3125 897 (by decide +kernel)) (Block.ok.part holds20_24 0 2177 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_22 3957 65) (Block.part data20_23 0 3125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 3957 65 (by decide +kernel)) (Block.ok.part holds20_23 0 3125 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.part data20_22 741 3216)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_22 741 3216 (by decide +kernel))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_21 1364 2659) (Block.part data20_22 0 741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 1364 2659 (by decide +kernel)) (Block.ok.part holds20_22 0 741 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_20 2041 1981) (Block.part data20_21 0 1364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 2041 1981 (by decide +kernel)) (Block.ok.part holds20_21 0 1364 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_19 2698 1324) (Block.part data20_20 0 2041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 2698 1324 (by decide +kernel)) (Block.ok.part holds20_20 0 2041 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_18 3371 651) (Block.part data20_19 0 2698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 3371 651 (by decide +kernel)) (Block.ok.part holds20_19 0 2698 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_17 3960 63) (Block.part data20_18 0 3371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 3960 63 (by decide +kernel)) (Block.ok.part holds20_18 0 3371 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.part data20_17 516 3444)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_17 516 3444 (by decide +kernel))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_16 1149 2873) (Block.part data20_17 0 516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 1149 2873 (by decide +kernel)) (Block.ok.part holds20_17 0 516 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_15 1679 2343) (Block.part data20_16 0 1149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 1679 2343 (by decide +kernel)) (Block.ok.part holds20_16 0 1149 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_14 2214 1808) (Block.part data20_15 0 1679))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 2214 1808 (by decide +kernel)) (Block.ok.part holds20_15 0 1679 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_13 2772 1250) (Block.part data20_14 0 2214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2772 1250 (by decide +kernel)) (Block.ok.part holds20_14 0 2214 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_12 3372 651) (Block.part data20_13 0 2772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 3372 651 (by decide +kernel)) (Block.ok.part holds20_13 0 2772 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_11 3660 362) (Block.part data20_12 0 3372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 3660 362 (by decide +kernel)) (Block.ok.part holds20_12 0 3372 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_10 4013 9) (Block.part data20_11 0 3660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 4013 9 (by decide +kernel)) (Block.ok.part holds20_11 0 3660 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.part data20_10 303 3710)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_10 303 3710 (by decide +kernel))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_9 637 3385) (Block.part data20_10 0 303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 637 3385 (by decide +kernel)) (Block.ok.part holds20_10 0 303 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_8 998 3025) (Block.part data20_9 0 637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 998 3025 (by decide +kernel)) (Block.ok.part holds20_9 0 637 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_7 1287 2735) (Block.part data20_8 0 998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1287 2735 (by decide +kernel)) (Block.ok.part holds20_8 0 998 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 1627 2395) (Block.part data20_7 0 1287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1627 2395 (by decide +kernel)) (Block.ok.part holds20_7 0 1287 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 1902 2120) (Block.part data20_6 0 1627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1902 2120 (by decide +kernel)) (Block.ok.part holds20_6 0 1627 (by decide +kernel)))
