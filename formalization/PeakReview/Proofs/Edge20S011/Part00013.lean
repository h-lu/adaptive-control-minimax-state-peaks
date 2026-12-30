module

public import PeakReview.Proofs.Edge20S011.Part00006

/-! Terminal root 20. The kernel checks every transition on 163,478 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_4 : Block.ok 20 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 2181 1570) (Block.part data23_3 0 762))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2181 1570 (by decide +kernel)) (Block.ok.part holds23_3 0 762 (by decide +kernel)))

theorem holds22_3 : Block.ok 20 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_1 3709 42) (Block.part data23_2 0 2181))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3709 42 (by decide +kernel)) (Block.ok.part holds23_2 0 2181 (by decide +kernel)))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.part data23_1 1499 2210)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 1499 2210 (by decide +kernel))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2467 1284) (Block.part data23_1 0 1499))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2467 1284 (by decide +kernel)) (Block.ok.part holds23_1 0 1499 (by decide +kernel)))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2467)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2467 (by decide +kernel))

theorem holds21_18 : Block.ok 20 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_13 3910 23) data22_14)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 3910 23 (by decide +kernel)) holds22_14)

theorem holds21_17 : Block.ok 20 data21_17 :=
  Block.pass (b := (Block.part data22_13 791 3119)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_13 791 3119 (by decide +kernel))

theorem holds21_16 : Block.ok 20 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_12 1740 2193) (Block.part data22_13 0 791))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 1740 2193 (by decide +kernel)) (Block.ok.part holds22_13 0 791 (by decide +kernel)))

theorem holds21_15 : Block.ok 20 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_11 2902 1030) (Block.part data22_12 0 1740))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 2902 1030 (by decide +kernel)) (Block.ok.part holds22_12 0 1740 (by decide +kernel)))

theorem holds21_14 : Block.ok 20 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_10 3903 30) (Block.part data22_11 0 2902))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 3903 30 (by decide +kernel)) (Block.ok.part holds22_11 0 2902 (by decide +kernel)))

theorem holds21_13 : Block.ok 20 data21_13 :=
  Block.pass (b := (Block.part data22_10 555 3348)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_10 555 3348 (by decide +kernel))

theorem holds21_12 : Block.ok 20 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_9 784 3149) (Block.part data22_10 0 555))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 784 3149 (by decide +kernel)) (Block.ok.part holds22_10 0 555 (by decide +kernel)))

theorem holds21_11 : Block.ok 20 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_8 937 2996) (Block.part data22_9 0 784))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 937 2996 (by decide +kernel)) (Block.ok.part holds22_9 0 784 (by decide +kernel)))

theorem holds21_10 : Block.ok 20 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_7 1279 2653) (Block.part data22_8 0 937))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 1279 2653 (by decide +kernel)) (Block.ok.part holds22_8 0 937 (by decide +kernel)))

theorem holds21_9 : Block.ok 20 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_6 1653 2280) (Block.part data22_7 0 1279))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1653 2280 (by decide +kernel)) (Block.ok.part holds22_7 0 1279 (by decide +kernel)))

theorem holds21_8 : Block.ok 20 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_5 1852 2081) (Block.part data22_6 0 1653))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1852 2081 (by decide +kernel)) (Block.ok.part holds22_6 0 1653 (by decide +kernel)))

theorem holds21_7 : Block.ok 20 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_4 2480 1453) (Block.part data22_5 0 1852))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2480 1453 (by decide +kernel)) (Block.ok.part holds22_5 0 1852 (by decide +kernel)))

theorem holds21_6 : Block.ok 20 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_3 3340 592) (Block.part data22_4 0 2480))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3340 592 (by decide +kernel)) (Block.ok.part holds22_4 0 2480 (by decide +kernel)))

theorem holds21_5 : Block.ok 20 data21_5 :=
  Block.pass (b := (Block.part data22_3 689 2651)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 689 2651 (by decide +kernel))

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 2100 1833) (Block.part data22_3 0 689))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2100 1833 (by decide +kernel)) (Block.ok.part holds22_3 0 689 (by decide +kernel)))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 3456 477) (Block.part data22_2 0 2100))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3456 477 (by decide +kernel)) (Block.ok.part holds22_2 0 2100 (by decide +kernel)))

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.part data22_1 1122 2334)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 1122 2334 (by decide +kernel))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2523 1409) (Block.part data22_1 0 1122))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2523 1409 (by decide +kernel)) (Block.ok.part holds22_1 0 1122 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2523)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2523 (by decide +kernel))

theorem holds20_23 : Block.ok 20 data20_23 :=
  Block.pass (b := (Block.part data21_18 907 2922)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_18 907 2922 (by decide +kernel))

theorem holds20_22 : Block.ok 20 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_17 2216 1612) (Block.part data21_18 0 907))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 2216 1612 (by decide +kernel)) (Block.ok.part holds21_18 0 907 (by decide +kernel)))

theorem holds20_21 : Block.ok 20 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_16 3027 801) (Block.part data21_17 0 2216))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 3027 801 (by decide +kernel)) (Block.ok.part holds21_17 0 2216 (by decide +kernel)))

theorem holds20_20 : Block.ok 20 data20_20 :=
  Block.pass (b := (Block.part data21_16 226 2801)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_16 226 2801 (by decide +kernel))

theorem holds20_19 : Block.ok 20 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_15 1177 2651) (Block.part data21_16 0 226))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 1177 2651 (by decide +kernel)) (Block.ok.part holds21_16 0 226 (by decide +kernel)))

theorem holds20_18 : Block.ok 20 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_14 2159 1669) (Block.part data21_15 0 1177))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 2159 1669 (by decide +kernel)) (Block.ok.part holds21_15 0 1177 (by decide +kernel)))

theorem holds20_17 : Block.ok 20 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_13 2872 956) (Block.part data21_14 0 2159))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2872 956 (by decide +kernel)) (Block.ok.part holds21_14 0 2159 (by decide +kernel)))

theorem holds20_16 : Block.ok 20 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_12 3375 453) (Block.part data21_13 0 2872))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3375 453 (by decide +kernel)) (Block.ok.part holds21_13 0 2872 (by decide +kernel)))

theorem holds20_15 : Block.ok 20 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_11 3702 126) (Block.part data21_12 0 3375))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 3702 126 (by decide +kernel)) (Block.ok.part holds21_12 0 3375 (by decide +kernel)))

theorem holds20_14 : Block.ok 20 data20_14 :=
  Block.pass (b := (Block.part data21_11 155 3547)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_11 155 3547 (by decide +kernel))

theorem holds20_13 : Block.ok 20 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_10 456 3372) (Block.part data21_11 0 155))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 456 3372 (by decide +kernel)) (Block.ok.part holds21_11 0 155 (by decide +kernel)))

theorem holds20_12 : Block.ok 20 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_9 682 3147) (Block.part data21_10 0 456))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 682 3147 (by decide +kernel)) (Block.ok.part holds21_10 0 456 (by decide +kernel)))

theorem holds20_11 : Block.ok 20 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_8 751 3077) (Block.part data21_9 0 682))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 751 3077 (by decide +kernel)) (Block.ok.part holds21_9 0 682 (by decide +kernel)))

theorem holds20_10 : Block.ok 20 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_7 1040 2788) (Block.part data21_8 0 751))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1040 2788 (by decide +kernel)) (Block.ok.part holds21_8 0 751 (by decide +kernel)))

theorem holds20_9 : Block.ok 20 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_6 1531 2297) (Block.part data21_7 0 1040))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1531 2297 (by decide +kernel)) (Block.ok.part holds21_7 0 1040 (by decide +kernel)))

theorem holds20_8 : Block.ok 20 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_5 2129 1699) (Block.part data21_6 0 1531))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2129 1699 (by decide +kernel)) (Block.ok.part holds21_6 0 1531 (by decide +kernel)))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_4 2873 955) (Block.part data21_5 0 2129))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2873 955 (by decide +kernel)) (Block.ok.part holds21_5 0 2129 (by decide +kernel)))

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.part data21_4 1 2872)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_4 1 2872 (by decide +kernel))
