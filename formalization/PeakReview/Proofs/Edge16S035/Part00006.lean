module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S035.Data

/-! Terminal root 16. The kernel checks every transition on 161,056 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S035
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds30_0 : Block.ok 16 data30_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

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

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.part data27_0 2213 1492)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 2213 1492 (by decide +kernel))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.part data27_0 782 1431)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 782 1431 (by decide +kernel))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 782)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 782 (by decide +kernel))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.part data26_2 537 2459)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_2 537 2459 (by decide +kernel))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_1 838 2158) (Block.part data26_2 0 537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 838 2158 (by decide +kernel)) (Block.ok.part holds26_2 0 537 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 1664 1332) (Block.part data26_1 0 838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 1664 1332 (by decide +kernel)) (Block.ok.part holds26_1 0 838 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1664)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1664 (by decide +kernel))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.part data25_3 712 2637)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_3 712 2637 (by decide +kernel))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 1030 2318) (Block.part data25_3 0 712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 1030 2318 (by decide +kernel)) (Block.ok.part holds25_3 0 712 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 1303 2045) (Block.part data25_2 0 1030))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 1303 2045 (by decide +kernel)) (Block.ok.part holds25_2 0 1030 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 2187 1161) (Block.part data25_1 0 1303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2187 1161 (by decide +kernel)) (Block.ok.part holds25_1 0 1303 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 2187)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 2187 (by decide +kernel))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.part data24_4 780 2691)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_4 780 2691 (by decide +kernel))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_3 801 2670) (Block.part data24_4 0 780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 801 2670 (by decide +kernel)) (Block.ok.part holds24_4 0 780 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_2 382 3089) (Block.part data24_3 0 801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 382 3089 (by decide +kernel)) (Block.ok.part holds24_3 0 801 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_1 244 3227) (Block.part data24_2 0 382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 244 3227 (by decide +kernel)) (Block.ok.part holds24_2 0 382 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 244 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.part data23_4 1697 2242)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_4 1697 2242 (by decide +kernel))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 2966 973) (Block.part data23_4 0 1697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2966 973 (by decide +kernel)) (Block.ok.part holds23_4 0 1697 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 3747 192) (Block.part data23_3 0 2966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3747 192 (by decide +kernel)) (Block.ok.part holds23_3 0 2966 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.part data23_2 392 3355)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 392 3355 (by decide +kernel))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 1609 2330) (Block.part data23_2 0 392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1609 2330 (by decide +kernel)) (Block.ok.part holds23_2 0 392 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2789 1149) (Block.part data23_1 0 1609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2789 1149 (by decide +kernel)) (Block.ok.part holds23_1 0 1609 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2789)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2789 (by decide +kernel))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.part data22_6 1178 2475)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_6 1178 2475 (by decide +kernel))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_5 2375 1277) (Block.part data22_6 0 1178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2375 1277 (by decide +kernel)) (Block.ok.part holds22_6 0 1178 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_4 3140 512) (Block.part data22_5 0 2375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3140 512 (by decide +kernel)) (Block.ok.part holds22_5 0 2375 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.part data22_4 267 2873)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 267 2873 (by decide +kernel))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 963 2689) (Block.part data22_4 0 267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 963 2689 (by decide +kernel)) (Block.ok.part holds22_4 0 267 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 2031 1621) (Block.part data22_3 0 963))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2031 1621 (by decide +kernel)) (Block.ok.part holds22_3 0 963 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 3463 189) (Block.part data22_2 0 2031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3463 189 (by decide +kernel)) (Block.ok.part holds22_2 0 2031 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 1028 2435)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 1028 2435 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2210 1442) (Block.part data22_1 0 1028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2210 1442 (by decide +kernel)) (Block.ok.part holds22_1 0 1028 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2210)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2210 (by decide +kernel))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.part data21_9 663 3041)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_9 663 3041 (by decide +kernel))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_8 1100 2603) (Block.part data21_9 0 663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1100 2603 (by decide +kernel)) (Block.ok.part holds21_9 0 663 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_7 1656 2047) (Block.part data21_8 0 1100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1656 2047 (by decide +kernel)) (Block.ok.part holds21_8 0 1100 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_6 2203 1500) (Block.part data21_7 0 1656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2203 1500 (by decide +kernel)) (Block.ok.part holds21_7 0 1656 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_5 2976 727) (Block.part data21_6 0 2203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2976 727 (by decide +kernel)) (Block.ok.part holds21_6 0 2203 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.part data21_5 172 2804)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 172 2804 (by decide +kernel))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 1159 2544) (Block.part data21_5 0 172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1159 2544 (by decide +kernel)) (Block.ok.part holds21_5 0 172 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 2229 1474) (Block.part data21_4 0 1159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2229 1474 (by decide +kernel)) (Block.ok.part holds21_4 0 1159 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 3335 368) (Block.part data21_3 0 2229))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3335 368 (by decide +kernel)) (Block.ok.part holds21_3 0 2229 (by decide +kernel)))
