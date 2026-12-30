module

public import PeakReview.Proofs.Edge16S049.Part00013

/-! Terminal root 16. The kernel checks every transition on 165,643 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S049
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_14 3899 58) (Block.part data22_15 0 3263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 3899 58 (by decide +kernel)) (Block.ok.part holds22_15 0 3263 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.part data22_14 467 3432)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_14 467 3432 (by decide +kernel))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_13 1036 2921) (Block.part data22_14 0 467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 1036 2921 (by decide +kernel)) (Block.ok.part holds22_14 0 467 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_12 1603 2354) (Block.part data22_13 0 1036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 1603 2354 (by decide +kernel)) (Block.ok.part holds22_13 0 1036 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_11 2238 1719) (Block.part data22_12 0 1603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 2238 1719 (by decide +kernel)) (Block.ok.part holds22_12 0 1603 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_10 2852 1105) (Block.part data22_11 0 2238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 2852 1105 (by decide +kernel)) (Block.ok.part holds22_11 0 2238 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_9 3486 471) (Block.part data22_10 0 2852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 3486 471 (by decide +kernel)) (Block.ok.part holds22_10 0 2852 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_8 3778 179) (Block.part data22_9 0 3486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 3778 179 (by decide +kernel)) (Block.ok.part holds22_9 0 3486 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.part data22_8 386 3392)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_8 386 3392 (by decide +kernel))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_7 855 3102) (Block.part data22_8 0 386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 855 3102 (by decide +kernel)) (Block.ok.part holds22_8 0 386 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 1175 2782) (Block.part data22_7 0 855))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1175 2782 (by decide +kernel)) (Block.ok.part holds22_7 0 855 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 1475 2482) (Block.part data22_6 0 1175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1475 2482 (by decide +kernel)) (Block.ok.part holds22_6 0 1175 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 1816 2141) (Block.part data22_5 0 1475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1816 2141 (by decide +kernel)) (Block.ok.part holds22_5 0 1475 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 2190 1767) (Block.part data22_4 0 1816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2190 1767 (by decide +kernel)) (Block.ok.part holds22_4 0 1816 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 2578 1379) (Block.part data22_3 0 2190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2578 1379 (by decide +kernel)) (Block.ok.part holds22_3 0 2190 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 3021 936) (Block.part data22_2 0 2578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3021 936 (by decide +kernel)) (Block.ok.part holds22_2 0 2578 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3473 484) (Block.part data22_1 0 3021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3473 484 (by decide +kernel)) (Block.ok.part holds22_1 0 3021 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3473)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3473 (by decide +kernel))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.part data21_24 1438 2548)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_24 1438 2548 (by decide +kernel))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_23 2597 1389) (Block.part data21_24 0 1438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 2597 1389 (by decide +kernel)) (Block.ok.part holds21_24 0 1438 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_22 3502 484) (Block.part data21_23 0 2597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 3502 484 (by decide +kernel)) (Block.ok.part holds21_23 0 2597 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.part data21_22 464 3038)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_22 464 3038 (by decide +kernel))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_21 1303 2683) (Block.part data21_22 0 464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 1303 2683 (by decide +kernel)) (Block.ok.part holds21_22 0 464 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_20 2113 1873) (Block.part data21_21 0 1303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 2113 1873 (by decide +kernel)) (Block.ok.part holds21_21 0 1303 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_19 2810 1176) (Block.part data21_20 0 2113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 2810 1176 (by decide +kernel)) (Block.ok.part holds21_20 0 2113 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_18 3541 445) (Block.part data21_19 0 2810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 3541 445 (by decide +kernel)) (Block.ok.part holds21_19 0 2810 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.part data21_18 174 3367)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_18 174 3367 (by decide +kernel))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_17 714 3272) (Block.part data21_18 0 174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 714 3272 (by decide +kernel)) (Block.ok.part holds21_18 0 174 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_16 1335 2651) (Block.part data21_17 0 714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 1335 2651 (by decide +kernel)) (Block.ok.part holds21_17 0 714 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_15 1879 2107) (Block.part data21_16 0 1335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 1879 2107 (by decide +kernel)) (Block.ok.part holds21_16 0 1335 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_14 2340 1646) (Block.part data21_15 0 1879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 2340 1646 (by decide +kernel)) (Block.ok.part holds21_15 0 1879 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_13 2873 1113) (Block.part data21_14 0 2340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2873 1113 (by decide +kernel)) (Block.ok.part holds21_14 0 2340 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_12 3392 593) (Block.part data21_13 0 2873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3392 593 (by decide +kernel)) (Block.ok.part holds21_13 0 2873 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_11 3799 187) (Block.part data21_12 0 3392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 3799 187 (by decide +kernel)) (Block.ok.part holds21_12 0 3392 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.part data21_11 284 3515)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_11 284 3515 (by decide +kernel))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_10 724 3262) (Block.part data21_11 0 284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 724 3262 (by decide +kernel)) (Block.ok.part holds21_11 0 284 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_9 1190 2796) (Block.part data21_10 0 724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 1190 2796 (by decide +kernel)) (Block.ok.part holds21_10 0 724 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_8 1551 2435) (Block.part data21_9 0 1190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1551 2435 (by decide +kernel)) (Block.ok.part holds21_9 0 1190 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_7 1867 2119) (Block.part data21_8 0 1551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1867 2119 (by decide +kernel)) (Block.ok.part holds21_8 0 1551 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 2082 1904) (Block.part data21_7 0 1867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2082 1904 (by decide +kernel)) (Block.ok.part holds21_7 0 1867 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 2326 1660) (Block.part data21_6 0 2082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2326 1660 (by decide +kernel)) (Block.ok.part holds21_6 0 2082 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 2601 1385) (Block.part data21_5 0 2326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2601 1385 (by decide +kernel)) (Block.ok.part holds21_5 0 2326 (by decide +kernel)))
