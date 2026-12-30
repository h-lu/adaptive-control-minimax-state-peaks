module

public import PeakReview.Proofs.Edge20S006.Part00041

/-! Terminal root 20. The kernel checks every transition on 167,252 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 1028 2897) (Block.part data16_5 0 1468))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1028 2897 (by decide +kernel)) (Block.ok.part holds16_5 0 1468 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 724 3202) (Block.part data16_4 0 1028))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 724 3202 (by decide +kernel)) (Block.ok.part holds16_4 0 1028 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 522 3403) (Block.part data16_3 0 724))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 522 3403 (by decide +kernel)) (Block.ok.part holds16_3 0 724 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 229 3697) (Block.part data16_2 0 522))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 229 3697 (by decide +kernel)) (Block.ok.part holds16_2 0 522 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 229))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 229 (by decide +kernel)))

theorem holds14_22 : Block.ok 20 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_25 3431 574) data15_26)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 3431 574 (by decide +kernel)) holds15_26)

theorem holds14_21 : Block.ok 20 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_24 2669 1336) (Block.part data15_25 0 3431))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 2669 1336 (by decide +kernel)) (Block.ok.part holds15_25 0 3431 (by decide +kernel)))

theorem holds14_20 : Block.ok 20 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_23 1927 2078) (Block.part data15_24 0 2669))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 1927 2078 (by decide +kernel)) (Block.ok.part holds15_24 0 2669 (by decide +kernel)))

theorem holds14_19 : Block.ok 20 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_22 1229 2775) (Block.part data15_23 0 1927))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 1229 2775 (by decide +kernel)) (Block.ok.part holds15_23 0 1927 (by decide +kernel)))

theorem holds14_18 : Block.ok 20 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_21 521 3484) (Block.part data15_22 0 1229))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 521 3484 (by decide +kernel)) (Block.ok.part holds15_22 0 1229 (by decide +kernel)))

theorem holds14_17 : Block.ok 20 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_19 3707 298) (Block.add data15_20 (Block.part data15_21 0 521)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 3707 298 (by decide +kernel)) (Block.ok.add holds15_20 (Block.ok.part holds15_21 0 521 (by decide +kernel))))

theorem holds14_16 : Block.ok 20 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_18 2910 1094) (Block.part data15_19 0 3707))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 2910 1094 (by decide +kernel)) (Block.ok.part holds15_19 0 3707 (by decide +kernel)))

theorem holds14_15 : Block.ok 20 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_17 2103 1902) (Block.part data15_18 0 2910))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 2103 1902 (by decide +kernel)) (Block.ok.part holds15_18 0 2910 (by decide +kernel)))

theorem holds14_14 : Block.ok 20 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_16 1420 2585) (Block.part data15_17 0 2103))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 1420 2585 (by decide +kernel)) (Block.ok.part holds15_17 0 2103 (by decide +kernel)))

theorem holds14_13 : Block.ok 20 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_15 714 3291) (Block.part data15_16 0 1420))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 714 3291 (by decide +kernel)) (Block.ok.part holds15_16 0 1420 (by decide +kernel)))

theorem holds14_12 : Block.ok 20 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_13 3993 11) (Block.add data15_14 (Block.part data15_15 0 714)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 3993 11 (by decide +kernel)) (Block.ok.add holds15_14 (Block.ok.part holds15_15 0 714 (by decide +kernel))))

theorem holds14_11 : Block.ok 20 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_12 3136 869) (Block.part data15_13 0 3993))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 3136 869 (by decide +kernel)) (Block.ok.part holds15_13 0 3993 (by decide +kernel)))

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_11 2264 1741) (Block.part data15_12 0 3136))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 2264 1741 (by decide +kernel)) (Block.ok.part holds15_12 0 3136 (by decide +kernel)))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_10 1394 2611) (Block.part data15_11 0 2264))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 1394 2611 (by decide +kernel)) (Block.ok.part holds15_11 0 2264 (by decide +kernel)))

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 656 3348) (Block.part data15_10 0 1394))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 656 3348 (by decide +kernel)) (Block.ok.part holds15_10 0 1394 (by decide +kernel)))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_7 3805 200) (Block.add data15_8 (Block.part data15_9 0 656)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 3805 200 (by decide +kernel)) (Block.ok.add holds15_8 (Block.ok.part holds15_9 0 656 (by decide +kernel))))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_6 3036 969) (Block.part data15_7 0 3805))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 3036 969 (by decide +kernel)) (Block.ok.part holds15_7 0 3805 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_5 2432 1573) (Block.part data15_6 0 3036))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 2432 1573 (by decide +kernel)) (Block.ok.part holds15_6 0 3036 (by decide +kernel)))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 1820 2184) (Block.part data15_5 0 2432))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 1820 2184 (by decide +kernel)) (Block.ok.part holds15_5 0 2432 (by decide +kernel)))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 1204 2801) (Block.part data15_4 0 1820))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 1204 2801 (by decide +kernel)) (Block.ok.part holds15_4 0 1820 (by decide +kernel)))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 710 3295) (Block.part data15_3 0 1204))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 710 3295 (by decide +kernel)) (Block.ok.part holds15_3 0 1204 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 397 3608) (Block.part data15_2 0 710))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 397 3608 (by decide +kernel)) (Block.ok.part holds15_2 0 710 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 397))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 397 (by decide +kernel)))

theorem holds13_18 : Block.ok 20 data13_18 :=
  Block.pass (b := (Block.add (Block.part data14_21 3371 628) data14_22)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 3371 628 (by decide +kernel)) holds14_22)

theorem holds13_17 : Block.ok 20 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_20 2624 1376) (Block.part data14_21 0 3371))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 2624 1376 (by decide +kernel)) (Block.ok.part holds14_21 0 3371 (by decide +kernel)))

theorem holds13_16 : Block.ok 20 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_19 1796 2203) (Block.part data14_20 0 2624))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 1796 2203 (by decide +kernel)) (Block.ok.part holds14_20 0 2624 (by decide +kernel)))

theorem holds13_15 : Block.ok 20 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_18 1072 2927) (Block.part data14_19 0 1796))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 1072 2927 (by decide +kernel)) (Block.ok.part holds14_19 0 1796 (by decide +kernel)))

theorem holds13_14 : Block.ok 20 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_17 359 3641) (Block.part data14_18 0 1072))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 359 3641 (by decide +kernel)) (Block.ok.part holds14_18 0 1072 (by decide +kernel)))

theorem holds13_13 : Block.ok 20 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_15 3502 498) (Block.add data14_16 (Block.part data14_17 0 359)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 3502 498 (by decide +kernel)) (Block.ok.add holds14_16 (Block.ok.part holds14_17 0 359 (by decide +kernel))))

theorem holds13_12 : Block.ok 20 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_14 2503 1496) (Block.part data14_15 0 3502))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 2503 1496 (by decide +kernel)) (Block.ok.part holds14_15 0 3502 (by decide +kernel)))

theorem holds13_11 : Block.ok 20 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_13 1589 2410) (Block.part data14_14 0 2503))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 1589 2410 (by decide +kernel)) (Block.ok.part holds14_14 0 2503 (by decide +kernel)))

theorem holds13_10 : Block.ok 20 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_12 764 3236) (Block.part data14_13 0 1589))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 764 3236 (by decide +kernel)) (Block.ok.part holds14_13 0 1589 (by decide +kernel)))

theorem holds13_9 : Block.ok 20 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_10 3905 95) (Block.add data14_11 (Block.part data14_12 0 764)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 3905 95 (by decide +kernel)) (Block.ok.add holds14_11 (Block.ok.part holds14_12 0 764 (by decide +kernel))))

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_9 2978 1021) (Block.part data14_10 0 3905))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 2978 1021 (by decide +kernel)) (Block.ok.part holds14_10 0 3905 (by decide +kernel)))

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 2015 1984) (Block.part data14_9 0 2978))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 2015 1984 (by decide +kernel)) (Block.ok.part holds14_9 0 2978 (by decide +kernel)))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 1087 2913) (Block.part data14_8 0 2015))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 1087 2913 (by decide +kernel)) (Block.ok.part holds14_8 0 2015 (by decide +kernel)))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 363 3636) (Block.part data14_7 0 1087))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 363 3636 (by decide +kernel)) (Block.ok.part holds14_7 0 1087 (by decide +kernel)))
