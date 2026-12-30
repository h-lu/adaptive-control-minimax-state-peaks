module

public import PeakReview.Proofs.Edge16S101S010.Part00013

/-! Terminal root 16. The kernel checks every transition on 166,650 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_15 935 3065) (Block.part data8_16 0 570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 935 3065 (by decide +kernel)) (Block.ok.part holds8_16 0 570 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_14 1261 2738) (Block.part data8_15 0 935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 1261 2738 (by decide +kernel)) (Block.ok.part holds8_15 0 935 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_13 1546 2454) (Block.part data8_14 0 1261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 1546 2454 (by decide +kernel)) (Block.ok.part holds8_14 0 1261 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_12 1912 2087) (Block.part data8_13 0 1546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 1912 2087 (by decide +kernel)) (Block.ok.part holds8_13 0 1546 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_11 2075 1925) (Block.part data8_12 0 1912))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 2075 1925 (by decide +kernel)) (Block.ok.part holds8_12 0 1912 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_10 2340 1659) (Block.part data8_11 0 2075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 2340 1659 (by decide +kernel)) (Block.ok.part holds8_11 0 2075 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_9 2506 1494) (Block.part data8_10 0 2340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 2506 1494 (by decide +kernel)) (Block.ok.part holds8_10 0 2340 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_8 2623 1376) (Block.part data8_9 0 2506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 2623 1376 (by decide +kernel)) (Block.ok.part holds8_9 0 2506 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_7 2409 1590) (Block.part data8_8 0 2623))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 2409 1590 (by decide +kernel)) (Block.ok.part holds8_8 0 2623 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_6 2172 1828) (Block.part data8_7 0 2409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2172 1828 (by decide +kernel)) (Block.ok.part holds8_7 0 2409 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_5 1988 2011) (Block.part data8_6 0 2172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 1988 2011 (by decide +kernel)) (Block.ok.part holds8_6 0 2172 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_4 1978 2022) (Block.part data8_5 0 1988))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1978 2022 (by decide +kernel)) (Block.ok.part holds8_5 0 1988 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 2243 1756) (Block.part data8_4 0 1978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2243 1756 (by decide +kernel)) (Block.ok.part holds8_4 0 1978 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 2603 1397) (Block.part data8_3 0 2243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2603 1397 (by decide +kernel)) (Block.ok.part holds8_3 0 2243 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 3135 864) (Block.part data8_2 0 2603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3135 864 (by decide +kernel)) (Block.ok.part holds8_2 0 2603 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3414 585) (Block.part data8_1 0 3135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3414 585 (by decide +kernel)) (Block.ok.part holds8_1 0 3135 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3414)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3414 (by decide +kernel))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_24 3168 809) data7_25)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 3168 809 (by decide +kernel)) holds7_25)

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_23 2565 1413) (Block.part data7_24 0 3168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 2565 1413 (by decide +kernel)) (Block.ok.part holds7_24 0 3168 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_22 1950 2027) (Block.part data7_23 0 2565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 1950 2027 (by decide +kernel)) (Block.ok.part holds7_23 0 2565 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_21 1397 2581) (Block.part data7_22 0 1950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 1397 2581 (by decide +kernel)) (Block.ok.part holds7_22 0 1950 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_20 917 3060) (Block.part data7_21 0 1397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 917 3060 (by decide +kernel)) (Block.ok.part holds7_21 0 1397 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_19 397 3580) (Block.part data7_20 0 917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 397 3580 (by decide +kernel)) (Block.ok.part holds7_20 0 917 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_17 3930 47) (Block.add data7_18 (Block.part data7_19 0 397)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 3930 47 (by decide +kernel)) (Block.ok.add holds7_18 (Block.ok.part holds7_19 0 397 (by decide +kernel))))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_16 3715 263) (Block.part data7_17 0 3930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 3715 263 (by decide +kernel)) (Block.ok.part holds7_17 0 3930 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_15 3589 388) (Block.part data7_16 0 3715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 3589 388 (by decide +kernel)) (Block.ok.part holds7_16 0 3715 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_14 3573 405) (Block.part data7_15 0 3589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 3573 405 (by decide +kernel)) (Block.ok.part holds7_15 0 3589 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_13 3571 406) (Block.part data7_14 0 3573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 3571 406 (by decide +kernel)) (Block.ok.part holds7_14 0 3573 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_12 3487 490) (Block.part data7_13 0 3571))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 3487 490 (by decide +kernel)) (Block.ok.part holds7_13 0 3571 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_11 3352 626) (Block.part data7_12 0 3487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 3352 626 (by decide +kernel)) (Block.ok.part holds7_12 0 3487 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_10 3088 889) (Block.part data7_11 0 3352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 3088 889 (by decide +kernel)) (Block.ok.part holds7_11 0 3352 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_9 2692 1286) (Block.part data7_10 0 3088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 2692 1286 (by decide +kernel)) (Block.ok.part holds7_10 0 3088 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_8 2097 1880) (Block.part data7_9 0 2692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2097 1880 (by decide +kernel)) (Block.ok.part holds7_9 0 2692 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_7 1482 2496) (Block.part data7_8 0 2097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 1482 2496 (by decide +kernel)) (Block.ok.part holds7_8 0 2097 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_6 866 3111) (Block.part data7_7 0 1482))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 866 3111 (by decide +kernel)) (Block.ok.part holds7_7 0 1482 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_5 263 3714) (Block.part data7_6 0 866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 263 3714 (by decide +kernel)) (Block.ok.part holds7_6 0 866 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 3866 111) (Block.add data7_4 (Block.part data7_5 0 263)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3866 111 (by decide +kernel)) (Block.ok.add holds7_4 (Block.ok.part holds7_5 0 263 (by decide +kernel))))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 3700 278) (Block.part data7_3 0 3866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3700 278 (by decide +kernel)) (Block.ok.part holds7_3 0 3866 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 3768 209) (Block.part data7_2 0 3700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3768 209 (by decide +kernel)) (Block.ok.part holds7_2 0 3700 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3908 69) (Block.part data7_1 0 3768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3908 69 (by decide +kernel)) (Block.ok.part holds7_1 0 3768 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3908)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3908 (by decide +kernel))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_22 3044 921) data6_23)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 3044 921 (by decide +kernel)) holds6_23)
