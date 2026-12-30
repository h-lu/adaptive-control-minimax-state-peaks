module

public import PeakReview.Proofs.Edge20S009.Part00006

/-! Terminal root 20. The kernel checks every transition on 167,189 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_7 : Block.ok 20 data22_7 :=
  Block.pass (b := (Block.part data23_5 551 2402)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_5 551 2402 (by decide +kernel))

theorem holds22_6 : Block.ok 20 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_4 1942 1914) (Block.part data23_5 0 551))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1942 1914 (by decide +kernel)) (Block.ok.part holds23_5 0 551 (by decide +kernel)))

theorem holds22_5 : Block.ok 20 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 3365 490) (Block.part data23_4 0 1942))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 3365 490 (by decide +kernel)) (Block.ok.part holds23_4 0 1942 (by decide +kernel)))

theorem holds22_4 : Block.ok 20 data22_4 :=
  Block.pass (b := (Block.part data23_3 482 2883)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_3 482 2883 (by decide +kernel))

theorem holds22_3 : Block.ok 20 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 1520 2336) (Block.part data23_3 0 482))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 1520 2336 (by decide +kernel)) (Block.ok.part holds23_3 0 482 (by decide +kernel)))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 2213 1642) (Block.part data23_2 0 1520))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2213 1642 (by decide +kernel)) (Block.ok.part holds23_2 0 1520 (by decide +kernel)))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2923 932) (Block.part data23_1 0 2213))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2923 932 (by decide +kernel)) (Block.ok.part holds23_1 0 2213 (by decide +kernel)))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2923)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2923 (by decide +kernel))

theorem holds21_20 : Block.ok 20 data21_20 :=
  Block.pass (b := (Block.part data22_16 657 3289)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_16 657 3289 (by decide +kernel))

theorem holds21_19 : Block.ok 20 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_15 1331 2614) (Block.part data22_16 0 657))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 1331 2614 (by decide +kernel)) (Block.ok.part holds22_16 0 657 (by decide +kernel)))

theorem holds21_18 : Block.ok 20 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_14 2165 1780) (Block.part data22_15 0 1331))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 2165 1780 (by decide +kernel)) (Block.ok.part holds22_15 0 1331 (by decide +kernel)))

theorem holds21_17 : Block.ok 20 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_13 2872 1074) (Block.part data22_14 0 2165))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 2872 1074 (by decide +kernel)) (Block.ok.part holds22_14 0 2165 (by decide +kernel)))

theorem holds21_16 : Block.ok 20 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_12 3351 594) (Block.part data22_13 0 2872))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 3351 594 (by decide +kernel)) (Block.ok.part holds22_13 0 2872 (by decide +kernel)))

theorem holds21_15 : Block.ok 20 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_11 3931 14) (Block.part data22_12 0 3351))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 3931 14 (by decide +kernel)) (Block.ok.part holds22_12 0 3351 (by decide +kernel)))

theorem holds21_14 : Block.ok 20 data21_14 :=
  Block.pass (b := (Block.part data22_11 595 3336)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_11 595 3336 (by decide +kernel))

theorem holds21_13 : Block.ok 20 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_10 1321 2625) (Block.part data22_11 0 595))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 1321 2625 (by decide +kernel)) (Block.ok.part holds22_11 0 595 (by decide +kernel)))

theorem holds21_12 : Block.ok 20 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_9 1986 1959) (Block.part data22_10 0 1321))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1986 1959 (by decide +kernel)) (Block.ok.part holds22_10 0 1321 (by decide +kernel)))

theorem holds21_11 : Block.ok 20 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_8 2817 1128) (Block.part data22_9 0 1986))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 2817 1128 (by decide +kernel)) (Block.ok.part holds22_9 0 1986 (by decide +kernel)))

theorem holds21_10 : Block.ok 20 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_7 3780 165) (Block.part data22_8 0 2817))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 3780 165 (by decide +kernel)) (Block.ok.part holds22_8 0 2817 (by decide +kernel)))

theorem holds21_9 : Block.ok 20 data21_9 :=
  Block.pass (b := (Block.part data22_7 966 2814)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 966 2814 (by decide +kernel))

theorem holds21_8 : Block.ok 20 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_6 1948 1998) (Block.part data22_7 0 966))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1948 1998 (by decide +kernel)) (Block.ok.part holds22_7 0 966 (by decide +kernel)))

theorem holds21_7 : Block.ok 20 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_5 3107 838) (Block.part data22_6 0 1948))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 3107 838 (by decide +kernel)) (Block.ok.part holds22_6 0 1948 (by decide +kernel)))

theorem holds21_6 : Block.ok 20 data21_6 :=
  Block.pass (b := (Block.part data22_5 286 2821)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_5 286 2821 (by decide +kernel))

theorem holds21_5 : Block.ok 20 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 997 2948) (Block.part data22_5 0 286))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 997 2948 (by decide +kernel)) (Block.ok.part holds22_5 0 286 (by decide +kernel)))

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 1550 2396) (Block.part data22_4 0 997))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1550 2396 (by decide +kernel)) (Block.ok.part holds22_4 0 997 (by decide +kernel)))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 1951 1994) (Block.part data22_3 0 1550))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 1951 1994 (by decide +kernel)) (Block.ok.part holds22_3 0 1550 (by decide +kernel)))

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2330 1615) (Block.part data22_2 0 1951))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2330 1615 (by decide +kernel)) (Block.ok.part holds22_2 0 1951 (by decide +kernel)))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2990 955) (Block.part data22_1 0 2330))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2990 955 (by decide +kernel)) (Block.ok.part holds22_1 0 2330 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2990)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2990 (by decide +kernel))

theorem holds20_26 : Block.ok 20 data20_26 :=
  Block.pass (b := (Block.part data21_20 749 3230)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_20 749 3230 (by decide +kernel))

theorem holds20_25 : Block.ok 20 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_19 1368 2611) (Block.part data21_20 0 749))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 1368 2611 (by decide +kernel)) (Block.ok.part holds21_20 0 749 (by decide +kernel)))

theorem holds20_24 : Block.ok 20 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_18 2097 1882) (Block.part data21_19 0 1368))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 2097 1882 (by decide +kernel)) (Block.ok.part holds21_19 0 1368 (by decide +kernel)))

theorem holds20_23 : Block.ok 20 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_17 2771 1207) (Block.part data21_18 0 2097))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 2771 1207 (by decide +kernel)) (Block.ok.part holds21_18 0 2097 (by decide +kernel)))

theorem holds20_22 : Block.ok 20 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_16 3257 722) (Block.part data21_17 0 2771))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 3257 722 (by decide +kernel)) (Block.ok.part holds21_17 0 2771 (by decide +kernel)))

theorem holds20_21 : Block.ok 20 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_15 3858 121) (Block.part data21_16 0 3257))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 3858 121 (by decide +kernel)) (Block.ok.part holds21_16 0 3257 (by decide +kernel)))

theorem holds20_20 : Block.ok 20 data20_20 :=
  Block.pass (b := (Block.part data21_15 480 3378)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_15 480 3378 (by decide +kernel))

theorem holds20_19 : Block.ok 20 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_14 1272 2706) (Block.part data21_15 0 480))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 1272 2706 (by decide +kernel)) (Block.ok.part holds21_15 0 480 (by decide +kernel)))

theorem holds20_18 : Block.ok 20 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_13 2001 1978) (Block.part data21_14 0 1272))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2001 1978 (by decide +kernel)) (Block.ok.part holds21_14 0 1272 (by decide +kernel)))

theorem holds20_17 : Block.ok 20 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_12 2684 1295) (Block.part data21_13 0 2001))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 2684 1295 (by decide +kernel)) (Block.ok.part holds21_13 0 2001 (by decide +kernel)))

theorem holds20_16 : Block.ok 20 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_11 3334 645) (Block.part data21_12 0 2684))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 3334 645 (by decide +kernel)) (Block.ok.part holds21_12 0 2684 (by decide +kernel)))

theorem holds20_15 : Block.ok 20 data20_15 :=
  Block.pass (b := (Block.part data21_11 361 2973)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_11 361 2973 (by decide +kernel))

theorem holds20_14 : Block.ok 20 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_10 1422 2556) (Block.part data21_11 0 361))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 1422 2556 (by decide +kernel)) (Block.ok.part holds21_11 0 361 (by decide +kernel)))
