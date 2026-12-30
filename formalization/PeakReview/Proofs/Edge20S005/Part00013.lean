module

public import PeakReview.Proofs.Edge20S005.Part00006

/-! Terminal root 20. The kernel checks every transition on 165,432 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_3 : Block.ok 20 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_1 3755 200) (Block.part data23_2 0 3103))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3755 200 (by decide +kernel)) (Block.ok.part holds23_2 0 3103 (by decide +kernel)))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.part data23_1 823 2932)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 823 2932 (by decide +kernel))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2040 1914) (Block.part data23_1 0 823))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2040 1914 (by decide +kernel)) (Block.ok.part holds23_1 0 823 (by decide +kernel)))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2040)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2040 (by decide +kernel))

theorem holds21_13 : Block.ok 20 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_10 3487 484) data22_11)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 3487 484 (by decide +kernel)) holds22_11)

theorem holds21_12 : Block.ok 20 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_9 2903 1068) (Block.part data22_10 0 3487))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 2903 1068 (by decide +kernel)) (Block.ok.part holds22_10 0 3487 (by decide +kernel)))

theorem holds21_11 : Block.ok 20 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_8 2313 1658) (Block.part data22_9 0 2903))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 2313 1658 (by decide +kernel)) (Block.ok.part holds22_9 0 2903 (by decide +kernel)))

theorem holds21_10 : Block.ok 20 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_7 2121 1850) (Block.part data22_8 0 2313))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2121 1850 (by decide +kernel)) (Block.ok.part holds22_8 0 2313 (by decide +kernel)))

theorem holds21_9 : Block.ok 20 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_6 2480 1491) (Block.part data22_7 0 2121))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 2480 1491 (by decide +kernel)) (Block.ok.part holds22_7 0 2121 (by decide +kernel)))

theorem holds21_8 : Block.ok 20 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_5 3350 622) (Block.part data22_6 0 2480))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 3350 622 (by decide +kernel)) (Block.ok.part holds22_6 0 2480 (by decide +kernel)))

theorem holds21_7 : Block.ok 20 data21_7 :=
  Block.pass (b := (Block.part data22_5 100 3250)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_5 100 3250 (by decide +kernel))

theorem holds21_6 : Block.ok 20 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_4 677 3294) (Block.part data22_5 0 100))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 677 3294 (by decide +kernel)) (Block.ok.part holds22_5 0 100 (by decide +kernel)))

theorem holds21_5 : Block.ok 20 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 1569 2402) (Block.part data22_4 0 677))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1569 2402 (by decide +kernel)) (Block.ok.part holds22_4 0 677 (by decide +kernel)))

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 2419 1552) (Block.part data22_3 0 1569))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2419 1552 (by decide +kernel)) (Block.ok.part holds22_3 0 1569 (by decide +kernel)))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 3229 742) (Block.part data22_2 0 2419))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3229 742 (by decide +kernel)) (Block.ok.part holds22_2 0 2419 (by decide +kernel)))

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.part data22_1 300 2929)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 300 2929 (by decide +kernel))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 1686 2285) (Block.part data22_1 0 300))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 1686 2285 (by decide +kernel)) (Block.ok.part holds22_1 0 300 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 1686)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 1686 (by decide +kernel))

theorem holds20_16 : Block.ok 20 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_12 3900 45) data21_13)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3900 45 (by decide +kernel)) holds21_13)

theorem holds20_15 : Block.ok 20 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_11 3716 228) (Block.part data21_12 0 3900))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 3716 228 (by decide +kernel)) (Block.ok.part holds21_12 0 3900 (by decide +kernel)))

theorem holds20_14 : Block.ok 20 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_10 3513 432) (Block.part data21_11 0 3716))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 3513 432 (by decide +kernel)) (Block.ok.part holds21_11 0 3716 (by decide +kernel)))

theorem holds20_13 : Block.ok 20 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_9 3499 446) (Block.part data21_10 0 3513))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3499 446 (by decide +kernel)) (Block.ok.part holds21_10 0 3513 (by decide +kernel)))

theorem holds20_12 : Block.ok 20 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_8 3833 111) (Block.part data21_9 0 3499))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3833 111 (by decide +kernel)) (Block.ok.part holds21_9 0 3499 (by decide +kernel)))

theorem holds20_11 : Block.ok 20 data20_11 :=
  Block.pass (b := (Block.part data21_8 535 3298)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 535 3298 (by decide +kernel))

theorem holds20_10 : Block.ok 20 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_7 1639 2306) (Block.part data21_8 0 535))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1639 2306 (by decide +kernel)) (Block.ok.part holds21_8 0 535 (by decide +kernel)))

theorem holds20_9 : Block.ok 20 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_6 2551 1394) (Block.part data21_7 0 1639))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2551 1394 (by decide +kernel)) (Block.ok.part holds21_7 0 1639 (by decide +kernel)))

theorem holds20_8 : Block.ok 20 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_5 3417 527) (Block.part data21_6 0 2551))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3417 527 (by decide +kernel)) (Block.ok.part holds21_6 0 2551 (by decide +kernel)))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.part data21_5 562 2855)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 562 2855 (by decide +kernel))

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 1437 2508) (Block.part data21_5 0 562))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1437 2508 (by decide +kernel)) (Block.ok.part holds21_5 0 562 (by decide +kernel)))

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 2204 1741) (Block.part data21_4 0 1437))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2204 1741 (by decide +kernel)) (Block.ok.part holds21_4 0 1437 (by decide +kernel)))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 3070 874) (Block.part data21_3 0 2204))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3070 874 (by decide +kernel)) (Block.ok.part holds21_3 0 2204 (by decide +kernel)))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_1 3839 106) (Block.part data21_2 0 3070))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3839 106 (by decide +kernel)) (Block.ok.part holds21_2 0 3070 (by decide +kernel)))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.part data21_1 919 2920)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 919 2920 (by decide +kernel))

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2383 1561) (Block.part data21_1 0 919))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2383 1561 (by decide +kernel)) (Block.ok.part holds21_1 0 919 (by decide +kernel)))

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2383)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2383 (by decide +kernel))

theorem holds19_20 : Block.ok 20 data19_20 :=
  Block.pass (b := (Block.part data20_16 113 3776)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_16 113 3776 (by decide +kernel))

theorem holds19_19 : Block.ok 20 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_15 42 3847) (Block.part data20_16 0 113))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 42 3847 (by decide +kernel)) (Block.ok.part holds20_16 0 113 (by decide +kernel)))

theorem holds19_18 : Block.ok 20 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_14 32 3856) (Block.part data20_15 0 42))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 32 3856 (by decide +kernel)) (Block.ok.part holds20_15 0 42 (by decide +kernel)))

theorem holds19_17 : Block.ok 20 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_13 131 3758) (Block.part data20_14 0 32))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 131 3758 (by decide +kernel)) (Block.ok.part holds20_14 0 32 (by decide +kernel)))

theorem holds19_16 : Block.ok 20 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_12 511 3378) (Block.part data20_13 0 131))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 511 3378 (by decide +kernel)) (Block.ok.part holds20_13 0 131 (by decide +kernel)))

theorem holds19_15 : Block.ok 20 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_11 1121 2767) (Block.part data20_12 0 511))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1121 2767 (by decide +kernel)) (Block.ok.part holds20_12 0 511 (by decide +kernel)))

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_10 1987 1902) (Block.part data20_11 0 1121))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 1987 1902 (by decide +kernel)) (Block.ok.part holds20_11 0 1121 (by decide +kernel)))
