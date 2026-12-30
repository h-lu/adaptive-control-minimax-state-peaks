module

public import PeakReview.Proofs.Edge20S013.Part00006

/-! Terminal root 20. The kernel checks every transition on 165,716 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.part data22_3 442 2816)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 442 2816 (by decide +kernel))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 1479 2503) (Block.part data22_3 0 442))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 1479 2503 (by decide +kernel)) (Block.ok.part holds22_3 0 442 (by decide +kernel)))

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2482 1501) (Block.part data22_2 0 1479))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2482 1501 (by decide +kernel)) (Block.ok.part holds22_2 0 1479 (by decide +kernel)))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3285 697) (Block.part data22_1 0 2482))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3285 697 (by decide +kernel)) (Block.ok.part holds22_1 0 2482 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3285)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3285 (by decide +kernel))

theorem holds20_34 : Block.ok 20 data20_34 :=
  Block.pass (b := (Block.part data21_25 1752 2232)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_25 1752 2232 (by decide +kernel))

theorem holds20_33 : Block.ok 20 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_24 3241 742) (Block.part data21_25 0 1752))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 3241 742 (by decide +kernel)) (Block.ok.part holds21_25 0 1752 (by decide +kernel)))

theorem holds20_32 : Block.ok 20 data20_32 :=
  Block.pass (b := (Block.part data21_24 693 2548)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_24 693 2548 (by decide +kernel))

theorem holds20_31 : Block.ok 20 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_23 2021 1962) (Block.part data21_24 0 693))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 2021 1962 (by decide +kernel)) (Block.ok.part holds21_24 0 693 (by decide +kernel)))

theorem holds20_30 : Block.ok 20 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_22 3448 536) (Block.part data21_23 0 2021))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 3448 536 (by decide +kernel)) (Block.ok.part holds21_23 0 2021 (by decide +kernel)))

theorem holds20_29 : Block.ok 20 data20_29 :=
  Block.pass (b := (Block.part data21_22 805 2643)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_22 805 2643 (by decide +kernel))

theorem holds20_28 : Block.ok 20 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_21 1711 2272) (Block.part data21_22 0 805))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 1711 2272 (by decide +kernel)) (Block.ok.part holds21_22 0 805 (by decide +kernel)))

theorem holds20_27 : Block.ok 20 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_20 2459 1524) (Block.part data21_21 0 1711))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 2459 1524 (by decide +kernel)) (Block.ok.part holds21_21 0 1711 (by decide +kernel)))

theorem holds20_26 : Block.ok 20 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_19 3182 801) (Block.part data21_20 0 2459))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 3182 801 (by decide +kernel)) (Block.ok.part holds21_20 0 2459 (by decide +kernel)))

theorem holds20_25 : Block.ok 20 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_18 3969 15) (Block.part data21_19 0 3182))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 3969 15 (by decide +kernel)) (Block.ok.part holds21_19 0 3182 (by decide +kernel)))

theorem holds20_24 : Block.ok 20 data20_24 :=
  Block.pass (b := (Block.part data21_18 757 3212)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_18 757 3212 (by decide +kernel))

theorem holds20_23 : Block.ok 20 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_17 1624 2359) (Block.part data21_18 0 757))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 1624 2359 (by decide +kernel)) (Block.ok.part holds21_18 0 757 (by decide +kernel)))

theorem holds20_22 : Block.ok 20 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_16 2577 1406) (Block.part data21_17 0 1624))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 2577 1406 (by decide +kernel)) (Block.ok.part holds21_17 0 1624 (by decide +kernel)))

theorem holds20_21 : Block.ok 20 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_15 3524 459) (Block.part data21_16 0 2577))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 3524 459 (by decide +kernel)) (Block.ok.part holds21_16 0 2577 (by decide +kernel)))

theorem holds20_20 : Block.ok 20 data20_20 :=
  Block.pass (b := (Block.part data21_15 504 3020)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_15 504 3020 (by decide +kernel))

theorem holds20_19 : Block.ok 20 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_14 1400 2584) (Block.part data21_15 0 504))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 1400 2584 (by decide +kernel)) (Block.ok.part holds21_15 0 504 (by decide +kernel)))

theorem holds20_18 : Block.ok 20 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_13 2102 1881) (Block.part data21_14 0 1400))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2102 1881 (by decide +kernel)) (Block.ok.part holds21_14 0 1400 (by decide +kernel)))

theorem holds20_17 : Block.ok 20 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_12 2653 1330) (Block.part data21_13 0 2102))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 2653 1330 (by decide +kernel)) (Block.ok.part holds21_13 0 2102 (by decide +kernel)))

theorem holds20_16 : Block.ok 20 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_11 3120 864) (Block.part data21_12 0 2653))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 3120 864 (by decide +kernel)) (Block.ok.part holds21_12 0 2653 (by decide +kernel)))

theorem holds20_15 : Block.ok 20 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_10 3663 320) (Block.part data21_11 0 3120))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 3663 320 (by decide +kernel)) (Block.ok.part holds21_11 0 3120 (by decide +kernel)))

theorem holds20_14 : Block.ok 20 data20_14 :=
  Block.pass (b := (Block.part data21_10 427 3236)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_10 427 3236 (by decide +kernel))

theorem holds20_13 : Block.ok 20 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_9 1171 2812) (Block.part data21_10 0 427))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 1171 2812 (by decide +kernel)) (Block.ok.part holds21_10 0 427 (by decide +kernel)))

theorem holds20_12 : Block.ok 20 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_8 1948 2035) (Block.part data21_9 0 1171))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1948 2035 (by decide +kernel)) (Block.ok.part holds21_9 0 1171 (by decide +kernel)))

theorem holds20_11 : Block.ok 20 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_7 2804 1180) (Block.part data21_8 0 1948))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 2804 1180 (by decide +kernel)) (Block.ok.part holds21_8 0 1948 (by decide +kernel)))

theorem holds20_10 : Block.ok 20 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_6 3693 290) (Block.part data21_7 0 2804))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3693 290 (by decide +kernel)) (Block.ok.part holds21_7 0 2804 (by decide +kernel)))

theorem holds20_9 : Block.ok 20 data20_9 :=
  Block.pass (b := (Block.part data21_6 738 2955)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_6 738 2955 (by decide +kernel))

theorem holds20_8 : Block.ok 20 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_5 1917 2066) (Block.part data21_6 0 738))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 1917 2066 (by decide +kernel)) (Block.ok.part holds21_6 0 738 (by decide +kernel)))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_4 2808 1175) (Block.part data21_5 0 1917))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2808 1175 (by decide +kernel)) (Block.ok.part holds21_5 0 1917 (by decide +kernel)))

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.part data21_4 45 2763)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_4 45 2763 (by decide +kernel))

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 1670 2314) (Block.part data21_4 0 45))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1670 2314 (by decide +kernel)) (Block.ok.part holds21_4 0 45 (by decide +kernel)))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 3170 813) (Block.part data21_3 0 1670))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3170 813 (by decide +kernel)) (Block.ok.part holds21_3 0 1670 (by decide +kernel)))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.part data21_2 754 2416)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 754 2416 (by decide +kernel))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2133 1850) (Block.part data21_2 0 754))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2133 1850 (by decide +kernel)) (Block.ok.part holds21_2 0 754 (by decide +kernel)))

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3167 816) (Block.part data21_1 0 2133))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3167 816 (by decide +kernel)) (Block.ok.part holds21_1 0 2133 (by decide +kernel)))

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3167)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3167 (by decide +kernel))

theorem holds19_45 : Block.ok 20 data19_45 :=
  Block.pass (b := (Block.part data20_34 1601 2335)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_34 1601 2335 (by decide +kernel))

theorem holds19_44 : Block.ok 20 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_33 3116 820) (Block.part data20_34 0 1601))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 3116 820 (by decide +kernel)) (Block.ok.part holds20_34 0 1601 (by decide +kernel)))
