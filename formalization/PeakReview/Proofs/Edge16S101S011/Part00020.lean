module

public import PeakReview.Proofs.Edge16S101S011.Part00013

/-! Terminal root 16. The kernel checks every transition on 166,166 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_17 3745 218) (Block.part data8_18 0 3477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 3745 218 (by decide +kernel)) (Block.ok.part holds8_18 0 3477 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.part data8_17 266 3479)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_17 266 3479 (by decide +kernel))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_16 624 3339) (Block.part data8_17 0 266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 624 3339 (by decide +kernel)) (Block.ok.part holds8_17 0 266 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_15 1047 2916) (Block.part data8_16 0 624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 1047 2916 (by decide +kernel)) (Block.ok.part holds8_16 0 624 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_14 1397 2566) (Block.part data8_15 0 1047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 1397 2566 (by decide +kernel)) (Block.ok.part holds8_15 0 1047 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_13 1835 2128) (Block.part data8_14 0 1397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 1835 2128 (by decide +kernel)) (Block.ok.part holds8_14 0 1397 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_12 2238 1725) (Block.part data8_13 0 1835))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 2238 1725 (by decide +kernel)) (Block.ok.part holds8_13 0 1835 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_11 2611 1352) (Block.part data8_12 0 2238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 2611 1352 (by decide +kernel)) (Block.ok.part holds8_12 0 2238 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_10 2560 1403) (Block.part data8_11 0 2611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 2560 1403 (by decide +kernel)) (Block.ok.part holds8_11 0 2611 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_9 2337 1626) (Block.part data8_10 0 2560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 2337 1626 (by decide +kernel)) (Block.ok.part holds8_10 0 2560 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_8 2079 1884) (Block.part data8_9 0 2337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 2079 1884 (by decide +kernel)) (Block.ok.part holds8_9 0 2337 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_7 1631 2332) (Block.part data8_8 0 2079))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 1631 2332 (by decide +kernel)) (Block.ok.part holds8_8 0 2079 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_6 1323 2640) (Block.part data8_7 0 1631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 1323 2640 (by decide +kernel)) (Block.ok.part holds8_7 0 1631 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_5 742 3221) (Block.part data8_6 0 1323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 742 3221 (by decide +kernel)) (Block.ok.part holds8_6 0 1323 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_4 417 3546) (Block.part data8_5 0 742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 417 3546 (by decide +kernel)) (Block.ok.part holds8_5 0 742 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_3 115 3848) (Block.part data8_4 0 417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 115 3848 (by decide +kernel)) (Block.ok.part holds8_4 0 417 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 3812 151) (Block.add data8_2 (Block.part data8_3 0 115)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3812 151 (by decide +kernel)) (Block.ok.add holds8_2 (Block.ok.part holds8_3 0 115 (by decide +kernel))))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3885 78) (Block.part data8_1 0 3812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3885 78 (by decide +kernel)) (Block.ok.part holds8_1 0 3812 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3885)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3885 (by decide +kernel))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.part data7_26 397 3583)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_26 397 3583 (by decide +kernel))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_25 588 3391) (Block.part data7_26 0 397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 588 3391 (by decide +kernel)) (Block.ok.part holds7_26 0 397 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_24 878 3101) (Block.part data7_25 0 588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 878 3101 (by decide +kernel)) (Block.ok.part holds7_25 0 588 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_23 1188 2792) (Block.part data7_24 0 878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 1188 2792 (by decide +kernel)) (Block.ok.part holds7_24 0 878 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_22 1467 2512) (Block.part data7_23 0 1188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 1467 2512 (by decide +kernel)) (Block.ok.part holds7_23 0 1188 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_21 1564 2415) (Block.part data7_22 0 1467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 1564 2415 (by decide +kernel)) (Block.ok.part holds7_22 0 1467 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_20 1611 2369) (Block.part data7_21 0 1564))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 1611 2369 (by decide +kernel)) (Block.ok.part holds7_21 0 1564 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_19 1427 2552) (Block.part data7_20 0 1611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 1427 2552 (by decide +kernel)) (Block.ok.part holds7_20 0 1611 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_18 1247 2732) (Block.part data7_19 0 1427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 1247 2732 (by decide +kernel)) (Block.ok.part holds7_19 0 1427 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_17 1170 2810) (Block.part data7_18 0 1247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 1170 2810 (by decide +kernel)) (Block.ok.part holds7_18 0 1247 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_16 1008 2971) (Block.part data7_17 0 1170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 1008 2971 (by decide +kernel)) (Block.ok.part holds7_17 0 1170 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_15 980 2999) (Block.part data7_16 0 1008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 980 2999 (by decide +kernel)) (Block.ok.part holds7_16 0 1008 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_14 987 2993) (Block.part data7_15 0 980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 987 2993 (by decide +kernel)) (Block.ok.part holds7_15 0 980 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_13 1006 2973) (Block.part data7_14 0 987))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 1006 2973 (by decide +kernel)) (Block.ok.part holds7_14 0 987 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_12 1213 2766) (Block.part data7_13 0 1006))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 1213 2766 (by decide +kernel)) (Block.ok.part holds7_13 0 1006 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_11 1241 2739) (Block.part data7_12 0 1213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 1241 2739 (by decide +kernel)) (Block.ok.part holds7_12 0 1213 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_10 1189 2790) (Block.part data7_11 0 1241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 1189 2790 (by decide +kernel)) (Block.ok.part holds7_11 0 1241 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_9 944 3035) (Block.part data7_10 0 1189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 944 3035 (by decide +kernel)) (Block.ok.part holds7_10 0 1189 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_8 557 3423) (Block.part data7_9 0 944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 557 3423 (by decide +kernel)) (Block.ok.part holds7_9 0 944 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_7 50 3929) (Block.part data7_8 0 557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 50 3929 (by decide +kernel)) (Block.ok.part holds7_8 0 557 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_5 3407 573) (Block.add data7_6 (Block.part data7_7 0 50)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3407 573 (by decide +kernel)) (Block.ok.add holds7_6 (Block.ok.part holds7_7 0 50 (by decide +kernel))))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 2602 1377) (Block.part data7_5 0 3407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2602 1377 (by decide +kernel)) (Block.ok.part holds7_5 0 3407 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 1869 2110) (Block.part data7_4 0 2602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1869 2110 (by decide +kernel)) (Block.ok.part holds7_4 0 2602 (by decide +kernel)))
