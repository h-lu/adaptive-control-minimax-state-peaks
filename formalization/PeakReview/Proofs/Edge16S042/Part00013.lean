module

public import PeakReview.Proofs.Edge16S042.Part00006

/-! Terminal root 16. The kernel checks every transition on 162,999 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S042
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.part data22_4 453 3034)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 453 3034 (by decide +kernel))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_3 1695 2169) (Block.part data22_4 0 453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1695 2169 (by decide +kernel)) (Block.ok.part holds22_4 0 453 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_2 3153 710) (Block.part data22_3 0 1695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3153 710 (by decide +kernel)) (Block.ok.part holds22_3 0 1695 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.part data22_2 897 2256)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 897 2256 (by decide +kernel))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 2622 1242) (Block.part data22_2 0 897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2622 1242 (by decide +kernel)) (Block.ok.part holds22_2 0 897 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 565 2057)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 565 2057 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2293 1570) (Block.part data22_1 0 565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2293 1570 (by decide +kernel)) (Block.ok.part holds22_1 0 565 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2293)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2293 (by decide +kernel))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.part data21_14 1771 2117)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_14 1771 2117 (by decide +kernel))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_13 3152 735) (Block.part data21_14 0 1771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 3152 735 (by decide +kernel)) (Block.ok.part holds21_14 0 1771 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.part data21_13 542 2610)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_13 542 2610 (by decide +kernel))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_12 1813 2075) (Block.part data21_13 0 542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 1813 2075 (by decide +kernel)) (Block.ok.part holds21_13 0 542 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_11 2984 903) (Block.part data21_12 0 1813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2984 903 (by decide +kernel)) (Block.ok.part holds21_12 0 1813 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.part data21_11 191 2793)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_11 191 2793 (by decide +kernel))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_10 1167 2721) (Block.part data21_11 0 191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 1167 2721 (by decide +kernel)) (Block.ok.part holds21_11 0 191 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_9 2093 1794) (Block.part data21_10 0 1167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2093 1794 (by decide +kernel)) (Block.ok.part holds21_10 0 1167 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_8 2817 1071) (Block.part data21_9 0 2093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 2817 1071 (by decide +kernel)) (Block.ok.part holds21_9 0 2093 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_7 3567 320) (Block.part data21_8 0 2817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 3567 320 (by decide +kernel)) (Block.ok.part holds21_8 0 2817 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.part data21_7 386 3181)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_7 386 3181 (by decide +kernel))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_6 1134 2754) (Block.part data21_7 0 386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1134 2754 (by decide +kernel)) (Block.ok.part holds21_7 0 386 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_5 1861 2026) (Block.part data21_6 0 1134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 1861 2026 (by decide +kernel)) (Block.ok.part holds21_6 0 1134 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 2483 1405) (Block.part data21_5 0 1861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2483 1405 (by decide +kernel)) (Block.ok.part holds21_5 0 1861 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 3309 578) (Block.part data21_4 0 2483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3309 578 (by decide +kernel)) (Block.ok.part holds21_4 0 2483 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.part data21_3 442 2867)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 442 2867 (by decide +kernel))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 1502 2386) (Block.part data21_3 0 442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1502 2386 (by decide +kernel)) (Block.ok.part holds21_3 0 442 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2461 1426) (Block.part data21_2 0 1502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2461 1426 (by decide +kernel)) (Block.ok.part holds21_2 0 1502 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3326 561) (Block.part data21_1 0 2461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3326 561 (by decide +kernel)) (Block.ok.part holds21_1 0 2461 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3326)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3326 (by decide +kernel))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.part data20_19 925 2909)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_19 925 2909 (by decide +kernel))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_18 1796 2037) (Block.part data20_19 0 925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 1796 2037 (by decide +kernel)) (Block.ok.part holds20_19 0 925 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_17 2595 1239) (Block.part data20_18 0 1796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 2595 1239 (by decide +kernel)) (Block.ok.part holds20_18 0 1796 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_16 3399 434) (Block.part data20_17 0 2595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 3399 434 (by decide +kernel)) (Block.ok.part holds20_17 0 2595 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.part data20_16 241 3158)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_16 241 3158 (by decide +kernel))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_15 894 2939) (Block.part data20_16 0 241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 894 2939 (by decide +kernel)) (Block.ok.part holds20_16 0 241 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_14 1461 2373) (Block.part data20_15 0 894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 1461 2373 (by decide +kernel)) (Block.ok.part holds20_15 0 894 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_13 2036 1797) (Block.part data20_14 0 1461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2036 1797 (by decide +kernel)) (Block.ok.part holds20_14 0 1461 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_12 2494 1340) (Block.part data20_13 0 2036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2494 1340 (by decide +kernel)) (Block.ok.part holds20_13 0 2036 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_11 2862 971) (Block.part data20_12 0 2494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 2862 971 (by decide +kernel)) (Block.ok.part holds20_12 0 2494 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_10 3161 672) (Block.part data20_11 0 2862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3161 672 (by decide +kernel)) (Block.ok.part holds20_11 0 2862 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_9 3342 492) (Block.part data20_10 0 3161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3342 492 (by decide +kernel)) (Block.ok.part holds20_10 0 3161 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_8 3511 322) (Block.part data20_9 0 3342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 3511 322 (by decide +kernel)) (Block.ok.part holds20_9 0 3342 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.part data20_8 10 3501)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_8 10 3501 (by decide +kernel))
