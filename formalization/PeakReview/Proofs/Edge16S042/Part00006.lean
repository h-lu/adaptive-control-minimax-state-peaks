module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S042.Data

/-! Terminal root 16. The kernel checks every transition on 165,808 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S042
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds34_0 : Block.ok 16 data34_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds33_0 : Block.ok 16 data33_0 :=
  Block.pass (b := data34_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds34_0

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

theorem holds29_1 : Block.ok 16 data29_1 :=
  Block.pass (b := (Block.part data30_0 1007 1269)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 1007 1269 (by decide +kernel))

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := (Block.part data30_0 0 1007)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 0 1007 (by decide +kernel))

theorem holds28_2 : Block.ok 16 data28_2 :=
  Block.pass (b := (Block.part data29_1 654 2044)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_1 654 2044 (by decide +kernel))

theorem holds28_1 : Block.ok 16 data28_1 :=
  Block.pass (b := (Block.add (Block.part data29_0 1458 1239) (Block.part data29_1 0 654))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_0 1458 1239 (by decide +kernel)) (Block.ok.part holds29_1 0 654 (by decide +kernel)))

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 1458)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 1458 (by decide +kernel))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.part data28_2 90 2776)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_2 90 2776 (by decide +kernel))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_1 47 2818) (Block.part data28_2 0 90))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 47 2818 (by decide +kernel)) (Block.ok.part holds28_2 0 90 (by decide +kernel)))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.add data28_0 (Block.part data28_1 0 47))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds28_0 (Block.ok.part holds28_1 0 47 (by decide +kernel)))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.part data27_2 1235 2309)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_2 1235 2309 (by decide +kernel))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_1 2023 1520) (Block.part data27_2 0 1235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 2023 1520 (by decide +kernel)) (Block.ok.part holds27_2 0 1235 (by decide +kernel)))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 2704 839) (Block.part data27_1 0 2023))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 2704 839 (by decide +kernel)) (Block.ok.part holds27_1 0 2023 (by decide +kernel)))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 2704)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 2704 (by decide +kernel))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.part data26_3 162 3123)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_3 162 3123 (by decide +kernel))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_1 3073 212) (Block.add data26_2 (Block.part data26_3 0 162)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 3073 212 (by decide +kernel)) (Block.ok.add holds26_2 (Block.ok.part holds26_3 0 162 (by decide +kernel))))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 2852 432) (Block.part data26_1 0 3073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 2852 432 (by decide +kernel)) (Block.ok.part holds26_1 0 3073 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 2852)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 2852 (by decide +kernel))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.part data25_3 376 3518)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_3 376 3518 (by decide +kernel))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 589 3304) (Block.part data25_3 0 376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 589 3304 (by decide +kernel)) (Block.ok.part holds25_3 0 376 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 703 3190) (Block.part data25_2 0 589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 703 3190 (by decide +kernel)) (Block.ok.part holds25_2 0 589 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 1332 2561) (Block.part data25_1 0 703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 1332 2561 (by decide +kernel)) (Block.ok.part holds25_1 0 703 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1332)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1332 (by decide +kernel))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.part data24_4 1684 2179)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_4 1684 2179 (by decide +kernel))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_3 2782 1081) (Block.part data24_4 0 1684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 2782 1081 (by decide +kernel)) (Block.ok.part holds24_4 0 1684 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.part data24_3 15 2767)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_3 15 2767 (by decide +kernel))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 657 3206) (Block.part data24_3 0 15))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 657 3206 (by decide +kernel)) (Block.ok.part holds24_3 0 15 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 1228 2635) (Block.part data24_2 0 657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 1228 2635 (by decide +kernel)) (Block.ok.part holds24_2 0 657 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2302 1561) (Block.part data24_1 0 1228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2302 1561 (by decide +kernel)) (Block.ok.part holds24_1 0 1228 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2302)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2302 (by decide +kernel))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.part data23_6 1280 2189)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_6 1280 2189 (by decide +kernel))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_5 2248 1221) (Block.part data23_6 0 1280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2248 1221 (by decide +kernel)) (Block.ok.part holds23_6 0 1280 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_4 3245 224) (Block.part data23_5 0 2248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3245 224 (by decide +kernel)) (Block.ok.part holds23_5 0 2248 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.part data23_4 742 2503)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_4 742 2503 (by decide +kernel))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 1468 2000) (Block.part data23_4 0 742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 1468 2000 (by decide +kernel)) (Block.ok.part holds23_4 0 742 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 1981 1488) (Block.part data23_3 0 1468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 1981 1488 (by decide +kernel)) (Block.ok.part holds23_3 0 1468 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_1 2865 604) (Block.part data23_2 0 1981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2865 604 (by decide +kernel)) (Block.ok.part holds23_2 0 1981 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.part data23_1 542 2323)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 542 2323 (by decide +kernel))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2250 1218) (Block.part data23_1 0 542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2250 1218 (by decide +kernel)) (Block.ok.part holds23_1 0 542 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2250)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2250 (by decide +kernel))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.part data22_9 1425 2439)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_9 1425 2439 (by decide +kernel))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_8 2583 1280) (Block.part data22_9 0 1425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 2583 1280 (by decide +kernel)) (Block.ok.part holds22_9 0 1425 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_7 3601 263) (Block.part data22_8 0 2583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 3601 263 (by decide +kernel)) (Block.ok.part holds22_8 0 2583 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.part data22_7 629 2972)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 629 2972 (by decide +kernel))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_6 1498 2365) (Block.part data22_7 0 629))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1498 2365 (by decide +kernel)) (Block.ok.part holds22_7 0 629 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_5 2510 1354) (Block.part data22_6 0 1498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2510 1354 (by decide +kernel)) (Block.ok.part holds22_6 0 1498 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_4 3487 376) (Block.part data22_5 0 2510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3487 376 (by decide +kernel)) (Block.ok.part holds22_5 0 2510 (by decide +kernel)))
