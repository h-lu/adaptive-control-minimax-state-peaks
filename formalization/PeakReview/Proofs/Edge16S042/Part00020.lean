module

public import PeakReview.Proofs.Edge16S042.Part00013

/-! Terminal root 16. The kernel checks every transition on 163,418 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S042
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_7 322 3512) (Block.part data20_8 0 10))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 322 3512 (by decide +kernel)) (Block.ok.part holds20_8 0 10 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 612 3221) (Block.part data20_7 0 322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 612 3221 (by decide +kernel)) (Block.ok.part holds20_7 0 322 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 985 2848) (Block.part data20_6 0 612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 985 2848 (by decide +kernel)) (Block.ok.part holds20_6 0 612 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 1539 2295) (Block.part data20_5 0 985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1539 2295 (by decide +kernel)) (Block.ok.part holds20_5 0 985 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 2039 1794) (Block.part data20_4 0 1539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2039 1794 (by decide +kernel)) (Block.ok.part holds20_4 0 1539 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 2547 1287) (Block.part data20_3 0 2039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2547 1287 (by decide +kernel)) (Block.ok.part holds20_3 0 2039 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 3045 788) (Block.part data20_2 0 2547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3045 788 (by decide +kernel)) (Block.ok.part holds20_2 0 2547 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3448 385) (Block.part data20_1 0 3045))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3448 385 (by decide +kernel)) (Block.ok.part holds20_1 0 3045 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3448)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3448 (by decide +kernel))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_21 3666 279) data19_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 3666 279 (by decide +kernel)) holds19_22)

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_20 3369 576) (Block.part data19_21 0 3666))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 3369 576 (by decide +kernel)) (Block.ok.part holds19_21 0 3666 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_19 3161 784) (Block.part data19_20 0 3369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 3161 784 (by decide +kernel)) (Block.ok.part holds19_20 0 3369 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_18 2978 967) (Block.part data19_19 0 3161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 2978 967 (by decide +kernel)) (Block.ok.part holds19_19 0 3161 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_17 2800 1145) (Block.part data19_18 0 2978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 2800 1145 (by decide +kernel)) (Block.ok.part holds19_18 0 2978 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_16 2519 1426) (Block.part data19_17 0 2800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 2519 1426 (by decide +kernel)) (Block.ok.part holds19_17 0 2800 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_15 2256 1689) (Block.part data19_16 0 2519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 2256 1689 (by decide +kernel)) (Block.ok.part holds19_16 0 2519 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_14 2072 1873) (Block.part data19_15 0 2256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2072 1873 (by decide +kernel)) (Block.ok.part holds19_15 0 2256 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_13 1883 2062) (Block.part data19_14 0 2072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 1883 2062 (by decide +kernel)) (Block.ok.part holds19_14 0 2072 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_12 1567 2378) (Block.part data19_13 0 1883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 1567 2378 (by decide +kernel)) (Block.ok.part holds19_13 0 1883 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_11 1455 2491) (Block.part data19_12 0 1567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1455 2491 (by decide +kernel)) (Block.ok.part holds19_12 0 1567 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_10 1203 2742) (Block.part data19_11 0 1455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 1203 2742 (by decide +kernel)) (Block.ok.part holds19_11 0 1455 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_9 969 2976) (Block.part data19_10 0 1203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 969 2976 (by decide +kernel)) (Block.ok.part holds19_10 0 1203 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 797 3148) (Block.part data19_9 0 969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 797 3148 (by decide +kernel)) (Block.ok.part holds19_9 0 969 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 628 3317) (Block.part data19_8 0 797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 628 3317 (by decide +kernel)) (Block.ok.part holds19_8 0 797 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 464 3481) (Block.part data19_7 0 628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 464 3481 (by decide +kernel)) (Block.ok.part holds19_7 0 628 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 433 3512) (Block.part data19_6 0 464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 433 3512 (by decide +kernel)) (Block.ok.part holds19_6 0 464 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 314 3631) (Block.part data19_5 0 433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 314 3631 (by decide +kernel)) (Block.ok.part holds19_5 0 433 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 271 3674) (Block.part data19_4 0 314))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 271 3674 (by decide +kernel)) (Block.ok.part holds19_4 0 314 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 137 3808) (Block.part data19_3 0 271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 137 3808 (by decide +kernel)) (Block.ok.part holds19_3 0 271 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 125 3820) (Block.part data19_2 0 137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 125 3820 (by decide +kernel)) (Block.ok.part holds19_2 0 137 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 125 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_20 3158 702) data18_21)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 3158 702 (by decide +kernel)) holds18_21)

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_19 2503 1357) (Block.part data18_20 0 3158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 2503 1357 (by decide +kernel)) (Block.ok.part holds18_20 0 3158 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_18 1710 2149) (Block.part data18_19 0 2503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 1710 2149 (by decide +kernel)) (Block.ok.part holds18_19 0 2503 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_17 875 2985) (Block.part data18_18 0 1710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 875 2985 (by decide +kernel)) (Block.ok.part holds18_18 0 1710 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_15 3812 48) (Block.add data18_16 (Block.part data18_17 0 875)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 3812 48 (by decide +kernel)) (Block.ok.add holds18_16 (Block.ok.part holds18_17 0 875 (by decide +kernel))))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_14 2849 1010) (Block.part data18_15 0 3812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 2849 1010 (by decide +kernel)) (Block.ok.part holds18_15 0 3812 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 1936 1924) (Block.part data18_14 0 2849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 1936 1924 (by decide +kernel)) (Block.ok.part holds18_14 0 2849 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 1063 2797) (Block.part data18_13 0 1936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 1063 2797 (by decide +kernel)) (Block.ok.part holds18_13 0 1936 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 309 3550) (Block.part data18_12 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 309 3550 (by decide +kernel)) (Block.ok.part holds18_12 0 1063 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 3332 528) (Block.add data18_10 (Block.part data18_11 0 309)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3332 528 (by decide +kernel)) (Block.ok.add holds18_10 (Block.ok.part holds18_11 0 309 (by decide +kernel))))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 2345 1515) (Block.part data18_9 0 3332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2345 1515 (by decide +kernel)) (Block.ok.part holds18_9 0 3332 (by decide +kernel)))
