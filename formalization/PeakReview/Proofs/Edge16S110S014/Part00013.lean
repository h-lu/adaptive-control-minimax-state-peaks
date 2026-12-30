module

public import PeakReview.Proofs.Edge16S110S014.Part00006

/-! Terminal root 16. The kernel checks every transition on 165,404 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_3 2639 1351) (Block.part data10_4 0 725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 2639 1351 (by decide +kernel)) (Block.ok.part holds10_4 0 725 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.part data10_3 744 1895)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 744 1895 (by decide +kernel))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_2 2857 1133) (Block.part data10_3 0 744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2857 1133 (by decide +kernel)) (Block.ok.part holds10_3 0 744 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.part data10_2 1053 1804)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 1053 1804 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_1 3053 937) (Block.part data10_2 0 1053))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3053 937 (by decide +kernel)) (Block.ok.part holds10_2 0 1053 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 1176 1877)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1176 1877 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 3414 575) (Block.part data10_1 0 1176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3414 575 (by decide +kernel)) (Block.ok.part holds10_1 0 1176 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1660 1754)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1660 1754 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1660)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1660 (by decide +kernel))

theorem holds8_39 : Block.ok 16 data8_39 :=
  Block.pass (b := (Block.part data9_29 693 3219)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_29 693 3219 (by decide +kernel))

theorem holds8_38 : Block.ok 16 data8_38 :=
  Block.pass (b := (Block.add (Block.part data9_28 1489 2422) (Block.part data9_29 0 693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_28 1489 2422 (by decide +kernel)) (Block.ok.part holds9_29 0 693 (by decide +kernel)))

theorem holds8_37 : Block.ok 16 data8_37 :=
  Block.pass (b := (Block.add (Block.part data9_27 2181 1731) (Block.part data9_28 0 1489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_27 2181 1731 (by decide +kernel)) (Block.ok.part holds9_28 0 1489 (by decide +kernel)))

theorem holds8_36 : Block.ok 16 data8_36 :=
  Block.pass (b := (Block.add (Block.part data9_26 2733 1178) (Block.part data9_27 0 2181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_26 2733 1178 (by decide +kernel)) (Block.ok.part holds9_27 0 2181 (by decide +kernel)))

theorem holds8_35 : Block.ok 16 data8_35 :=
  Block.pass (b := (Block.add (Block.part data9_25 3573 339) (Block.part data9_26 0 2733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_25 3573 339 (by decide +kernel)) (Block.ok.part holds9_26 0 2733 (by decide +kernel)))

theorem holds8_34 : Block.ok 16 data8_34 :=
  Block.pass (b := (Block.part data9_25 685 2888)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_25 685 2888 (by decide +kernel))

theorem holds8_33 : Block.ok 16 data8_33 :=
  Block.pass (b := (Block.add (Block.part data9_24 1593 2318) (Block.part data9_25 0 685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_24 1593 2318 (by decide +kernel)) (Block.ok.part holds9_25 0 685 (by decide +kernel)))

theorem holds8_32 : Block.ok 16 data8_32 :=
  Block.pass (b := (Block.add (Block.part data9_23 2496 1416) (Block.part data9_24 0 1593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_23 2496 1416 (by decide +kernel)) (Block.ok.part holds9_24 0 1593 (by decide +kernel)))

theorem holds8_31 : Block.ok 16 data8_31 :=
  Block.pass (b := (Block.add (Block.part data9_22 3365 546) (Block.part data9_23 0 2496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_22 3365 546 (by decide +kernel)) (Block.ok.part holds9_23 0 2496 (by decide +kernel)))

theorem holds8_30 : Block.ok 16 data8_30 :=
  Block.pass (b := (Block.part data9_22 597 2768)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_22 597 2768 (by decide +kernel))

theorem holds8_29 : Block.ok 16 data8_29 :=
  Block.pass (b := (Block.add (Block.part data9_21 1585 2327) (Block.part data9_22 0 597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_21 1585 2327 (by decide +kernel)) (Block.ok.part holds9_22 0 597 (by decide +kernel)))

theorem holds8_28 : Block.ok 16 data8_28 :=
  Block.pass (b := (Block.add (Block.part data9_20 2604 1307) (Block.part data9_21 0 1585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_20 2604 1307 (by decide +kernel)) (Block.ok.part holds9_21 0 1585 (by decide +kernel)))

theorem holds8_27 : Block.ok 16 data8_27 :=
  Block.pass (b := (Block.add (Block.part data9_19 3811 101) (Block.part data9_20 0 2604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_19 3811 101 (by decide +kernel)) (Block.ok.part holds9_20 0 2604 (by decide +kernel)))

theorem holds8_26 : Block.ok 16 data8_26 :=
  Block.pass (b := (Block.part data9_19 1116 2695)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_19 1116 2695 (by decide +kernel))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.add (Block.part data9_18 2439 1472) (Block.part data9_19 0 1116))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_18 2439 1472 (by decide +kernel)) (Block.ok.part holds9_19 0 1116 (by decide +kernel)))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.add (Block.part data9_17 3625 287) (Block.part data9_18 0 2439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 3625 287 (by decide +kernel)) (Block.ok.part holds9_18 0 2439 (by decide +kernel)))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.part data9_17 960 2665)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_17 960 2665 (by decide +kernel))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.add (Block.part data9_16 2099 1812) (Block.part data9_17 0 960))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 2099 1812 (by decide +kernel)) (Block.ok.part holds9_17 0 960 (by decide +kernel)))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_15 3062 850) (Block.part data9_16 0 2099))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 3062 850 (by decide +kernel)) (Block.ok.part holds9_16 0 2099 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.part data9_15 212 2850)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_15 212 2850 (by decide +kernel))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.add (Block.part data9_14 1268 2643) (Block.part data9_15 0 212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 1268 2643 (by decide +kernel)) (Block.ok.part holds9_15 0 212 (by decide +kernel)))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.add (Block.part data9_13 2346 1566) (Block.part data9_14 0 1268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 2346 1566 (by decide +kernel)) (Block.ok.part holds9_14 0 1268 (by decide +kernel)))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_12 3388 523) (Block.part data9_13 0 2346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 3388 523 (by decide +kernel)) (Block.ok.part holds9_13 0 2346 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.part data9_12 450 2938)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_12 450 2938 (by decide +kernel))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_11 1367 2545) (Block.part data9_12 0 450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 1367 2545 (by decide +kernel)) (Block.ok.part holds9_12 0 450 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_10 2309 1602) (Block.part data9_11 0 1367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 2309 1602 (by decide +kernel)) (Block.ok.part holds9_11 0 1367 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_9 3448 464) (Block.part data9_10 0 2309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 3448 464 (by decide +kernel)) (Block.ok.part holds9_10 0 2309 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.part data9_9 570 2878)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_9 570 2878 (by decide +kernel))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_8 1523 2388) (Block.part data9_9 0 570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 1523 2388 (by decide +kernel)) (Block.ok.part holds9_9 0 570 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_7 2498 1414) (Block.part data9_8 0 1523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 2498 1414 (by decide +kernel)) (Block.ok.part holds9_8 0 1523 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_6 3535 376) (Block.part data9_7 0 2498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 3535 376 (by decide +kernel)) (Block.ok.part holds9_7 0 2498 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.part data9_6 668 2867)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 668 2867 (by decide +kernel))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_5 1671 2241) (Block.part data9_6 0 668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 1671 2241 (by decide +kernel)) (Block.ok.part holds9_6 0 668 (by decide +kernel)))
