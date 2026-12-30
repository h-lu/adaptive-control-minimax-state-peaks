module

public import PeakReview.Proofs.Edge20S002.Part00006

/-! Terminal root 20. The kernel checks every transition on 166,489 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_3 1962 1841) (Block.part data21_4 0 934))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1962 1841 (by decide +kernel)) (Block.ok.part holds21_4 0 934 (by decide +kernel)))

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_2 3271 531) (Block.part data21_3 0 1962))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3271 531 (by decide +kernel)) (Block.ok.part holds21_3 0 1962 (by decide +kernel)))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.part data21_2 1129 2142)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 1129 2142 (by decide +kernel))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_1 3021 782) (Block.part data21_2 0 1129))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3021 782 (by decide +kernel)) (Block.ok.part holds21_2 0 1129 (by decide +kernel)))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.part data21_1 790 2231)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 790 2231 (by decide +kernel))

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2395 1407) (Block.part data21_1 0 790))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2395 1407 (by decide +kernel)) (Block.ok.part holds21_1 0 790 (by decide +kernel)))

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2395)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2395 (by decide +kernel))

theorem holds19_21 : Block.ok 20 data19_21 :=
  Block.pass (b := (Block.part data20_15 609 3224)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_15 609 3224 (by decide +kernel))

theorem holds19_20 : Block.ok 20 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_14 1189 2643) (Block.part data20_15 0 609))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 1189 2643 (by decide +kernel)) (Block.ok.part holds20_15 0 609 (by decide +kernel)))

theorem holds19_19 : Block.ok 20 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_13 1713 2120) (Block.part data20_14 0 1189))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 1713 2120 (by decide +kernel)) (Block.ok.part holds20_14 0 1189 (by decide +kernel)))

theorem holds19_18 : Block.ok 20 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_12 2239 1593) (Block.part data20_13 0 1713))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2239 1593 (by decide +kernel)) (Block.ok.part holds20_13 0 1713 (by decide +kernel)))

theorem holds19_17 : Block.ok 20 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_11 2833 999) (Block.part data20_12 0 2239))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 2833 999 (by decide +kernel)) (Block.ok.part holds20_12 0 2239 (by decide +kernel)))

theorem holds19_16 : Block.ok 20 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_10 3320 513) (Block.part data20_11 0 2833))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3320 513 (by decide +kernel)) (Block.ok.part holds20_11 0 2833 (by decide +kernel)))

theorem holds19_15 : Block.ok 20 data19_15 :=
  Block.pass (b := (Block.part data20_10 55 3265)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_10 55 3265 (by decide +kernel))

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_9 584 3248) (Block.part data20_10 0 55))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 584 3248 (by decide +kernel)) (Block.ok.part holds20_10 0 55 (by decide +kernel)))

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_8 1561 2271) (Block.part data20_9 0 584))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1561 2271 (by decide +kernel)) (Block.ok.part holds20_9 0 584 (by decide +kernel)))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_7 2752 1081) (Block.part data20_8 0 1561))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2752 1081 (by decide +kernel)) (Block.ok.part holds20_8 0 1561 (by decide +kernel)))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.part data20_7 371 2381)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_7 371 2381 (by decide +kernel))

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_6 1560 2272) (Block.part data20_7 0 371))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1560 2272 (by decide +kernel)) (Block.ok.part holds20_7 0 371 (by decide +kernel)))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_5 2582 1251) (Block.part data20_6 0 1560))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2582 1251 (by decide +kernel)) (Block.ok.part holds20_6 0 1560 (by decide +kernel)))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.part data20_5 41 2541)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_5 41 2541 (by decide +kernel))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_4 1373 2459) (Block.part data20_5 0 41))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1373 2459 (by decide +kernel)) (Block.ok.part holds20_5 0 41 (by decide +kernel)))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_3 2990 842) (Block.part data20_4 0 1373))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2990 842 (by decide +kernel)) (Block.ok.part holds20_4 0 1373 (by decide +kernel)))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.part data20_3 732 2258)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_3 732 2258 (by decide +kernel))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 1953 1880) (Block.part data20_3 0 732))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1953 1880 (by decide +kernel)) (Block.ok.part holds20_3 0 732 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_1 3307 525) (Block.part data20_2 0 1953))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3307 525 (by decide +kernel)) (Block.ok.part holds20_2 0 1953 (by decide +kernel)))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.part data20_1 919 2388)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_1 919 2388 (by decide +kernel))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2227 1605) (Block.part data20_1 0 919))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2227 1605 (by decide +kernel)) (Block.ok.part holds20_1 0 919 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2227)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2227 (by decide +kernel))

theorem holds18_27 : Block.ok 20 data18_27 :=
  Block.pass (b := (Block.part data19_21 518 3451)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_21 518 3451 (by decide +kernel))

theorem holds18_26 : Block.ok 20 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_20 1042 2926) (Block.part data19_21 0 518))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 1042 2926 (by decide +kernel)) (Block.ok.part holds19_21 0 518 (by decide +kernel)))

theorem holds18_25 : Block.ok 20 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_19 1509 2459) (Block.part data19_20 0 1042))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1509 2459 (by decide +kernel)) (Block.ok.part holds19_20 0 1042 (by decide +kernel)))

theorem holds18_24 : Block.ok 20 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_18 1943 2025) (Block.part data19_19 0 1509))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 1943 2025 (by decide +kernel)) (Block.ok.part holds19_19 0 1509 (by decide +kernel)))

theorem holds18_23 : Block.ok 20 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_17 2404 1564) (Block.part data19_18 0 1943))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 2404 1564 (by decide +kernel)) (Block.ok.part holds19_18 0 1943 (by decide +kernel)))

theorem holds18_22 : Block.ok 20 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_16 2884 1084) (Block.part data19_17 0 2404))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 2884 1084 (by decide +kernel)) (Block.ok.part holds19_17 0 2404 (by decide +kernel)))

theorem holds18_21 : Block.ok 20 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_15 3324 644) (Block.part data19_16 0 2884))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 3324 644 (by decide +kernel)) (Block.ok.part holds19_16 0 2884 (by decide +kernel)))

theorem holds18_20 : Block.ok 20 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_14 3735 233) (Block.part data19_15 0 3324))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 3735 233 (by decide +kernel)) (Block.ok.part holds19_15 0 3324 (by decide +kernel)))

theorem holds18_19 : Block.ok 20 data18_19 :=
  Block.pass (b := (Block.part data19_14 460 3275)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_14 460 3275 (by decide +kernel))

theorem holds18_18 : Block.ok 20 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_13 1049 2919) (Block.part data19_14 0 460))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 1049 2919 (by decide +kernel)) (Block.ok.part holds19_14 0 460 (by decide +kernel)))

theorem holds18_17 : Block.ok 20 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_12 1955 2013) (Block.part data19_13 0 1049))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 1955 2013 (by decide +kernel)) (Block.ok.part holds19_13 0 1049 (by decide +kernel)))

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_11 2881 1087) (Block.part data19_12 0 1955))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 2881 1087 (by decide +kernel)) (Block.ok.part holds19_12 0 1955 (by decide +kernel)))

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_10 3954 15) (Block.part data19_11 0 2881))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 3954 15 (by decide +kernel)) (Block.ok.part holds19_11 0 2881 (by decide +kernel)))
