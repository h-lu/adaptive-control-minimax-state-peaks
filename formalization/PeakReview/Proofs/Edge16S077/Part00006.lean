module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S077.Data

/-! Terminal root 16. The kernel checks every transition on 161,996 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S077
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds33_0 : Block.ok 16 data33_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds32_0 : Block.ok 16 data32_0 :=
  Block.pass (b := data33_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds33_0

theorem holds31_0 : Block.ok 16 data31_0 :=
  Block.pass (b := data32_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds32_0

theorem holds30_0 : Block.ok 16 data30_0 :=
  Block.pass (b := data31_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds31_0

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := data30_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds30_0

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := data29_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds29_0

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := data28_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds28_0

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.part data27_0 1283 1471)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 1283 1471 (by decide +kernel))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1283)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1283 (by decide +kernel))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 1991 257) data26_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 1991 257 (by decide +kernel)) holds26_1)

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1991)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1991 (by decide +kernel))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.part data25_1 1040 2567)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_1 1040 2567 (by decide +kernel))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 2214 1392) (Block.part data25_1 0 1040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2214 1392 (by decide +kernel)) (Block.ok.part holds25_1 0 1040 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 2214)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 2214 (by decide +kernel))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.part data24_2 372 2808)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_2 372 2808 (by decide +kernel))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 755 2425) (Block.part data24_2 0 372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 755 2425 (by decide +kernel)) (Block.ok.part holds24_2 0 372 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 1315 1864) (Block.part data24_1 0 755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 1315 1864 (by decide +kernel)) (Block.ok.part holds24_1 0 755 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 1315)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 1315 (by decide +kernel))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.part data23_3 1238 2705)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_3 1238 2705 (by decide +kernel))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_2 2574 1369) (Block.part data23_3 0 1238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2574 1369 (by decide +kernel)) (Block.ok.part holds23_3 0 1238 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.part data23_2 175 2399)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 175 2399 (by decide +kernel))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_1 1970 1973) (Block.part data23_2 0 175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1970 1973 (by decide +kernel)) (Block.ok.part holds23_2 0 175 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_0 3877 66) (Block.part data23_1 0 1970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3877 66 (by decide +kernel)) (Block.ok.part holds23_1 0 1970 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.part data23_0 2299 1578)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 2299 1578 (by decide +kernel))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.part data23_0 1146 1153)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 1146 1153 (by decide +kernel))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 1146)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 1146 (by decide +kernel))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.part data22_7 658 3027)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 658 3027 (by decide +kernel))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_6 1754 1931) (Block.part data22_7 0 658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1754 1931 (by decide +kernel)) (Block.ok.part holds22_7 0 658 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_5 2875 810) (Block.part data22_6 0 1754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2875 810 (by decide +kernel)) (Block.ok.part holds22_6 0 1754 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.part data22_5 402 2473)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_5 402 2473 (by decide +kernel))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_4 1929 1755) (Block.part data22_5 0 402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1929 1755 (by decide +kernel)) (Block.ok.part holds22_5 0 402 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_3 3469 216) (Block.part data22_4 0 1929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3469 216 (by decide +kernel)) (Block.ok.part holds22_4 0 1929 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.part data22_3 1360 2109)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 1360 2109 (by decide +kernel))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_2 2773 912) (Block.part data22_3 0 1360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2773 912 (by decide +kernel)) (Block.ok.part holds22_3 0 1360 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.part data22_2 617 2156)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 617 2156 (by decide +kernel))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 2182 1503) (Block.part data22_2 0 617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2182 1503 (by decide +kernel)) (Block.ok.part holds22_2 0 617 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 87 2095)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 87 2095 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 1842 1842) (Block.part data22_1 0 87))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 1842 1842 (by decide +kernel)) (Block.ok.part holds22_1 0 87 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 1842)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 1842 (by decide +kernel))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.part data21_12 1227 2701)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_12 1227 2701 (by decide +kernel))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_11 2248 1679) (Block.part data21_12 0 1227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2248 1679 (by decide +kernel)) (Block.ok.part holds21_12 0 1227 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_10 3224 703) (Block.part data21_11 0 2248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 3224 703 (by decide +kernel)) (Block.ok.part holds21_11 0 2248 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.part data21_10 431 2793)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_10 431 2793 (by decide +kernel))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_9 1622 2305) (Block.part data21_10 0 431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 1622 2305 (by decide +kernel)) (Block.ok.part holds21_10 0 431 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_8 2716 1211) (Block.part data21_9 0 1622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 2716 1211 (by decide +kernel)) (Block.ok.part holds21_9 0 1622 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.part data21_8 17 2699)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 17 2699 (by decide +kernel))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_7 1329 2598) (Block.part data21_8 0 17))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1329 2598 (by decide +kernel)) (Block.ok.part holds21_8 0 17 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_6 2770 1157) (Block.part data21_7 0 1329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2770 1157 (by decide +kernel)) (Block.ok.part holds21_7 0 1329 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.part data21_6 173 2597)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_6 173 2597 (by decide +kernel))
