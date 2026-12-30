module

public import PeakReview.Proofs.Edge16S049.Part00027

/-! Terminal root 16. The kernel checks every transition on 165,060 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S049
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_15 3216 704) (Block.add data19_16 (Block.part data19_17 0 103)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 3216 704 (by decide +kernel)) (Block.ok.add holds19_16 (Block.ok.part holds19_17 0 103 (by decide +kernel))))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_14 2480 1440) (Block.part data19_15 0 3216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2480 1440 (by decide +kernel)) (Block.ok.part holds19_15 0 3216 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_13 1649 2271) (Block.part data19_14 0 2480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 1649 2271 (by decide +kernel)) (Block.ok.part holds19_14 0 2480 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_12 880 3040) (Block.part data19_13 0 1649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 880 3040 (by decide +kernel)) (Block.ok.part holds19_13 0 1649 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_11 133 3788) (Block.part data19_12 0 880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 133 3788 (by decide +kernel)) (Block.ok.part holds19_12 0 880 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_9 3291 629) (Block.add data19_10 (Block.part data19_11 0 133)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 3291 629 (by decide +kernel)) (Block.ok.add holds19_10 (Block.ok.part holds19_11 0 133 (by decide +kernel))))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_8 2435 1485) (Block.part data19_9 0 3291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 2435 1485 (by decide +kernel)) (Block.ok.part holds19_9 0 3291 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_7 1459 2461) (Block.part data19_8 0 2435))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 1459 2461 (by decide +kernel)) (Block.ok.part holds19_8 0 2435 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_6 645 3275) (Block.part data19_7 0 1459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 645 3275 (by decide +kernel)) (Block.ok.part holds19_7 0 1459 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 3805 115) (Block.add data19_5 (Block.part data19_6 0 645)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3805 115 (by decide +kernel)) (Block.ok.add holds19_5 (Block.ok.part holds19_6 0 645 (by decide +kernel))))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 2886 1034) (Block.part data19_4 0 3805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2886 1034 (by decide +kernel)) (Block.ok.part holds19_4 0 3805 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 1929 1991) (Block.part data19_3 0 2886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1929 1991 (by decide +kernel)) (Block.ok.part holds19_3 0 2886 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 994 2926) (Block.part data19_2 0 1929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 994 2926 (by decide +kernel)) (Block.ok.part holds19_2 0 1929 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 994 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_21 3317 711) data18_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 3317 711 (by decide +kernel)) holds18_22)

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_20 2693 1335) (Block.part data18_21 0 3317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 2693 1335 (by decide +kernel)) (Block.ok.part holds18_21 0 3317 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_19 2042 1987) (Block.part data18_20 0 2693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 2042 1987 (by decide +kernel)) (Block.ok.part holds18_20 0 2693 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_18 1165 2863) (Block.part data18_19 0 2042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 1165 2863 (by decide +kernel)) (Block.ok.part holds18_19 0 2042 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_17 496 3532) (Block.part data18_18 0 1165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 496 3532 (by decide +kernel)) (Block.ok.part holds18_18 0 1165 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_15 4016 12) (Block.add data18_16 (Block.part data18_17 0 496)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 4016 12 (by decide +kernel)) (Block.ok.add holds18_16 (Block.ok.part holds18_17 0 496 (by decide +kernel))))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_14 3396 632) (Block.part data18_15 0 4016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3396 632 (by decide +kernel)) (Block.ok.part holds18_15 0 4016 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_13 2678 1351) (Block.part data18_14 0 3396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 2678 1351 (by decide +kernel)) (Block.ok.part holds18_14 0 3396 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_12 2093 1935) (Block.part data18_13 0 2678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2093 1935 (by decide +kernel)) (Block.ok.part holds18_13 0 2678 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_11 1502 2526) (Block.part data18_12 0 2093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 1502 2526 (by decide +kernel)) (Block.ok.part holds18_12 0 2093 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_10 889 3139) (Block.part data18_11 0 1502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 889 3139 (by decide +kernel)) (Block.ok.part holds18_11 0 1502 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 440 3589) (Block.part data18_10 0 889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 440 3589 (by decide +kernel)) (Block.ok.part holds18_10 0 889 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 3970 58) (Block.add data18_8 (Block.part data18_9 0 440)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 3970 58 (by decide +kernel)) (Block.ok.add holds18_8 (Block.ok.part holds18_9 0 440 (by decide +kernel))))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 3562 467) (Block.part data18_7 0 3970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 3562 467 (by decide +kernel)) (Block.ok.part holds18_7 0 3970 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 3064 964) (Block.part data18_6 0 3562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 3064 964 (by decide +kernel)) (Block.ok.part holds18_6 0 3562 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 2544 1484) (Block.part data18_5 0 3064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 2544 1484 (by decide +kernel)) (Block.ok.part holds18_5 0 3064 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 2021 2008) (Block.part data18_4 0 2544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2021 2008 (by decide +kernel)) (Block.ok.part holds18_4 0 2544 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 1480 2548) (Block.part data18_3 0 2021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1480 2548 (by decide +kernel)) (Block.ok.part holds18_3 0 2021 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 788 3240) (Block.part data18_2 0 1480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 788 3240 (by decide +kernel)) (Block.ok.part holds18_2 0 1480 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 788 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_18 2393 1444) data17_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 2393 1444 (by decide +kernel)) holds17_19)

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_17 1008 2829) (Block.part data17_18 0 2393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 1008 2829 (by decide +kernel)) (Block.ok.part holds17_18 0 2393 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 3413 423) (Block.add data17_16 (Block.part data17_17 0 1008)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 3413 423 (by decide +kernel)) (Block.ok.add holds17_16 (Block.ok.part holds17_17 0 1008 (by decide +kernel))))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 2067 1770) (Block.part data17_15 0 3413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 2067 1770 (by decide +kernel)) (Block.ok.part holds17_15 0 3413 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_13 868 2969) (Block.part data17_14 0 2067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 868 2969 (by decide +kernel)) (Block.ok.part holds17_14 0 2067 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 3486 351) (Block.add data17_12 (Block.part data17_13 0 868)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 3486 351 (by decide +kernel)) (Block.ok.add holds17_12 (Block.ok.part holds17_13 0 868 (by decide +kernel))))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 2285 1551) (Block.part data17_11 0 3486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 2285 1551 (by decide +kernel)) (Block.ok.part holds17_11 0 3486 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_9 1122 2715) (Block.part data17_10 0 2285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 1122 2715 (by decide +kernel)) (Block.ok.part holds17_10 0 2285 (by decide +kernel)))
