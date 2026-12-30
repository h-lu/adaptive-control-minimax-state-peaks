module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S002.Data

/-! Terminal root 20. The kernel checks every transition on 160,118 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds34_0 : Block.ok 20 data34_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds33_0 : Block.ok 20 data33_0 :=
  Block.pass (b := data34_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds34_0

theorem holds32_0 : Block.ok 20 data32_0 :=
  Block.pass (b := data33_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds33_0

theorem holds31_0 : Block.ok 20 data31_0 :=
  Block.pass (b := data32_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds32_0

theorem holds30_0 : Block.ok 20 data30_0 :=
  Block.pass (b := data31_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds31_0

theorem holds29_0 : Block.ok 20 data29_0 :=
  Block.pass (b := data30_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds30_0

theorem holds28_0 : Block.ok 20 data28_0 :=
  Block.pass (b := data29_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds29_0

theorem holds27_0 : Block.ok 20 data27_0 :=
  Block.pass (b := data28_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds28_0

theorem holds26_0 : Block.ok 20 data26_0 :=
  Block.pass (b := data27_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds27_0

theorem holds25_2 : Block.ok 20 data25_2 :=
  Block.pass (b := (Block.part data26_0 1963 1975)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 1963 1975 (by decide +kernel))

theorem holds25_1 : Block.ok 20 data25_1 :=
  Block.pass (b := (Block.part data26_0 435 1528)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 435 1528 (by decide +kernel))

theorem holds25_0 : Block.ok 20 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 435)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 435 (by decide +kernel))

theorem holds24_3 : Block.ok 20 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_1 2932 29) data25_2)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2932 29 (by decide +kernel)) holds25_2)

theorem holds24_2 : Block.ok 20 data24_2 :=
  Block.pass (b := (Block.part data25_1 505 2427)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_1 505 2427 (by decide +kernel))

theorem holds24_1 : Block.ok 20 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 1500 1461) (Block.part data25_1 0 505))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 1500 1461 (by decide +kernel)) (Block.ok.part holds25_1 0 505 (by decide +kernel)))

theorem holds24_0 : Block.ok 20 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1500)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1500 (by decide +kernel))

theorem holds23_5 : Block.ok 20 data23_5 :=
  Block.pass (b := (Block.part data24_3 784 2977)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_3 784 2977 (by decide +kernel))

theorem holds23_4 : Block.ok 20 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_2 1861 1899) (Block.part data24_3 0 784))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1861 1899 (by decide +kernel)) (Block.ok.part holds24_3 0 784 (by decide +kernel)))

theorem holds23_3 : Block.ok 20 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_1 3239 522) (Block.part data24_2 0 1861))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 3239 522 (by decide +kernel)) (Block.ok.part holds24_2 0 1861 (by decide +kernel)))

theorem holds23_2 : Block.ok 20 data23_2 :=
  Block.pass (b := (Block.part data24_1 1100 2139)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 1100 2139 (by decide +kernel))

theorem holds23_1 : Block.ok 20 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2231 1529) (Block.part data24_1 0 1100))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2231 1529 (by decide +kernel)) (Block.ok.part holds24_1 0 1100 (by decide +kernel)))

theorem holds23_0 : Block.ok 20 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2231)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2231 (by decide +kernel))

theorem holds22_7 : Block.ok 20 data22_7 :=
  Block.pass (b := (Block.part data23_5 743 2956)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_5 743 2956 (by decide +kernel))

theorem holds22_6 : Block.ok 20 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_4 1541 2157) (Block.part data23_5 0 743))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1541 2157 (by decide +kernel)) (Block.ok.part holds23_5 0 743 (by decide +kernel)))

theorem holds22_5 : Block.ok 20 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 2569 1129) (Block.part data23_4 0 1541))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2569 1129 (by decide +kernel)) (Block.ok.part holds23_4 0 1541 (by decide +kernel)))

theorem holds22_4 : Block.ok 20 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 3331 367) (Block.part data23_3 0 2569))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3331 367 (by decide +kernel)) (Block.ok.part holds23_3 0 2569 (by decide +kernel)))

theorem holds22_3 : Block.ok 20 data22_3 :=
  Block.pass (b := (Block.part data23_2 520 2811)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 520 2811 (by decide +kernel))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 1150 2548) (Block.part data23_2 0 520))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1150 2548 (by decide +kernel)) (Block.ok.part holds23_2 0 520 (by decide +kernel)))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2526 1172) (Block.part data23_1 0 1150))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2526 1172 (by decide +kernel)) (Block.ok.part holds23_1 0 1150 (by decide +kernel)))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2526)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2526 (by decide +kernel))

theorem holds21_10 : Block.ok 20 data21_10 :=
  Block.pass (b := (Block.part data22_7 605 3123)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 605 3123 (by decide +kernel))

theorem holds21_9 : Block.ok 20 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_6 1175 2552) (Block.part data22_7 0 605))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1175 2552 (by decide +kernel)) (Block.ok.part holds22_7 0 605 (by decide +kernel)))

theorem holds21_8 : Block.ok 20 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_5 1807 1920) (Block.part data22_6 0 1175))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1807 1920 (by decide +kernel)) (Block.ok.part holds22_6 0 1175 (by decide +kernel)))

theorem holds21_7 : Block.ok 20 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_4 2775 952) (Block.part data22_5 0 1807))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2775 952 (by decide +kernel)) (Block.ok.part holds22_5 0 1807 (by decide +kernel)))

theorem holds21_6 : Block.ok 20 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_3 3563 165) (Block.part data22_4 0 2775))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3563 165 (by decide +kernel)) (Block.ok.part holds22_4 0 2775 (by decide +kernel)))

theorem holds21_5 : Block.ok 20 data21_5 :=
  Block.pass (b := (Block.part data22_3 716 2847)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 716 2847 (by decide +kernel))

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 1850 1877) (Block.part data22_3 0 716))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 1850 1877 (by decide +kernel)) (Block.ok.part holds22_3 0 716 (by decide +kernel)))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 2855 872) (Block.part data22_2 0 1850))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2855 872 (by decide +kernel)) (Block.ok.part holds22_2 0 1850 (by decide +kernel)))

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.part data22_1 1003 1852)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 1003 1852 (by decide +kernel))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2432 1295) (Block.part data22_1 0 1003))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2432 1295 (by decide +kernel)) (Block.ok.part holds22_1 0 1003 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2432)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2432 (by decide +kernel))

theorem holds20_15 : Block.ok 20 data20_15 :=
  Block.pass (b := (Block.part data21_10 561 3242)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_10 561 3242 (by decide +kernel))

theorem holds20_14 : Block.ok 20 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_9 1334 2469) (Block.part data21_10 0 561))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 1334 2469 (by decide +kernel)) (Block.ok.part holds21_10 0 561 (by decide +kernel)))

theorem holds20_13 : Block.ok 20 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_8 2081 1721) (Block.part data21_9 0 1334))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 2081 1721 (by decide +kernel)) (Block.ok.part holds21_9 0 1334 (by decide +kernel)))

theorem holds20_12 : Block.ok 20 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_7 2980 823) (Block.part data21_8 0 2081))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 2980 823 (by decide +kernel)) (Block.ok.part holds21_8 0 2081 (by decide +kernel)))

theorem holds20_11 : Block.ok 20 data20_11 :=
  Block.pass (b := (Block.part data21_7 176 2804)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_7 176 2804 (by decide +kernel))

theorem holds20_10 : Block.ok 20 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_6 1245 2557) (Block.part data21_7 0 176))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1245 2557 (by decide +kernel)) (Block.ok.part holds21_7 0 176 (by decide +kernel)))

theorem holds20_9 : Block.ok 20 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_5 2227 1576) (Block.part data21_6 0 1245))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2227 1576 (by decide +kernel)) (Block.ok.part holds21_6 0 1245 (by decide +kernel)))

theorem holds20_8 : Block.ok 20 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_4 3367 435) (Block.part data21_5 0 2227))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3367 435 (by decide +kernel)) (Block.ok.part holds21_5 0 2227 (by decide +kernel)))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.part data21_4 934 2433)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_4 934 2433 (by decide +kernel))
