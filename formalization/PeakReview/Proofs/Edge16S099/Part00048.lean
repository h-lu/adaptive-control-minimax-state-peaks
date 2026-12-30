module

public import PeakReview.Proofs.Edge16S099.Part00041

/-! Terminal root 16. The kernel checks every transition on 166,928 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S099
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_6 2224 1741) (Block.part data24_7 0 2930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 2224 1741 (by decide +kernel)) (Block.ok.part holds24_7 0 2930 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_5 1542 2424) (Block.part data24_6 0 2224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1542 2424 (by decide +kernel)) (Block.ok.part holds24_6 0 2224 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_4 846 3119) (Block.part data24_5 0 1542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 846 3119 (by decide +kernel)) (Block.ok.part holds24_5 0 1542 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_3 278 3687) (Block.part data24_4 0 846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 278 3687 (by decide +kernel)) (Block.ok.part holds24_4 0 846 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 3721 244) (Block.add data24_2 (Block.part data24_3 0 278)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 3721 244 (by decide +kernel)) (Block.ok.add holds24_2 (Block.ok.part holds24_3 0 278 (by decide +kernel))))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 3506 459) (Block.part data24_1 0 3721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3506 459 (by decide +kernel)) (Block.ok.part holds24_1 0 3721 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 3506)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 3506 (by decide +kernel))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_30 2869 1156) data23_31)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 2869 1156 (by decide +kernel)) holds23_31)

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_29 1815 2210) (Block.part data23_30 0 2869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 1815 2210 (by decide +kernel)) (Block.ok.part holds23_30 0 2869 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_28 623 3402) (Block.part data23_29 0 1815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_28 623 3402 (by decide +kernel)) (Block.ok.part holds23_29 0 1815 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_26 3325 699) (Block.add data23_27 (Block.part data23_28 0 623)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 3325 699 (by decide +kernel)) (Block.ok.add holds23_27 (Block.ok.part holds23_28 0 623 (by decide +kernel))))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_25 2164 1861) (Block.part data23_26 0 3325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 2164 1861 (by decide +kernel)) (Block.ok.part holds23_26 0 3325 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_24 1040 2985) (Block.part data23_25 0 2164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 1040 2985 (by decide +kernel)) (Block.ok.part holds23_25 0 2164 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_23 13 4012) (Block.part data23_24 0 1040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 13 4012 (by decide +kernel)) (Block.ok.part holds23_24 0 1040 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_21 3134 890) (Block.add data23_22 (Block.part data23_23 0 13)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 3134 890 (by decide +kernel)) (Block.ok.add holds23_22 (Block.ok.part holds23_23 0 13 (by decide +kernel))))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_20 2245 1780) (Block.part data23_21 0 3134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 2245 1780 (by decide +kernel)) (Block.ok.part holds23_21 0 3134 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_19 1465 2560) (Block.part data23_20 0 2245))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 1465 2560 (by decide +kernel)) (Block.ok.part holds23_20 0 2245 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_18 788 3237) (Block.part data23_19 0 1465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 788 3237 (by decide +kernel)) (Block.ok.part holds23_19 0 1465 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_17 233 3792) (Block.part data23_18 0 788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 233 3792 (by decide +kernel)) (Block.ok.part holds23_18 0 788 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_15 3724 301) (Block.add data23_16 (Block.part data23_17 0 233)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 3724 301 (by decide +kernel)) (Block.ok.add holds23_16 (Block.ok.part holds23_17 0 233 (by decide +kernel))))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_14 3241 784) (Block.part data23_15 0 3724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 3241 784 (by decide +kernel)) (Block.ok.part holds23_15 0 3724 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_13 2727 1298) (Block.part data23_14 0 3241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 2727 1298 (by decide +kernel)) (Block.ok.part holds23_14 0 3241 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_12 2182 1843) (Block.part data23_13 0 2727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 2182 1843 (by decide +kernel)) (Block.ok.part holds23_13 0 2727 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_11 1732 2293) (Block.part data23_12 0 2182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 1732 2293 (by decide +kernel)) (Block.ok.part holds23_12 0 2182 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_10 1250 2774) (Block.part data23_11 0 1732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 1250 2774 (by decide +kernel)) (Block.ok.part holds23_11 0 1732 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_9 826 3199) (Block.part data23_10 0 1250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 826 3199 (by decide +kernel)) (Block.ok.part holds23_10 0 1250 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_8 183 3842) (Block.part data23_9 0 826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 183 3842 (by decide +kernel)) (Block.ok.part holds23_9 0 826 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_6 3842 183) (Block.add data23_7 (Block.part data23_8 0 183)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 3842 183 (by decide +kernel)) (Block.ok.add holds23_7 (Block.ok.part holds23_8 0 183 (by decide +kernel))))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 3822 202) (Block.part data23_6 0 3842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 3822 202 (by decide +kernel)) (Block.ok.part holds23_6 0 3842 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 3874 151) (Block.part data23_5 0 3822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3874 151 (by decide +kernel)) (Block.ok.part holds23_5 0 3822 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 3879 146) (Block.part data23_4 0 3874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 3879 146 (by decide +kernel)) (Block.ok.part holds23_4 0 3874 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 3941 84) (Block.part data23_3 0 3879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3941 84 (by decide +kernel)) (Block.ok.part holds23_3 0 3879 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 4005 20) (Block.part data23_2 0 3941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 4005 20 (by decide +kernel)) (Block.ok.part holds23_2 0 3941 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3941 83) (Block.part data23_1 0 4005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3941 83 (by decide +kernel)) (Block.ok.part holds23_1 0 4005 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3941)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3941 (by decide +kernel))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_26 2937 1014) data22_27)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 2937 1014 (by decide +kernel)) holds22_27)

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_25 2223 1728) (Block.part data22_26 0 2937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 2223 1728 (by decide +kernel)) (Block.ok.part holds22_26 0 2937 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_24 1466 2485) (Block.part data22_25 0 2223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 1466 2485 (by decide +kernel)) (Block.ok.part holds22_25 0 2223 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_23 627 3324) (Block.part data22_24 0 1466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 627 3324 (by decide +kernel)) (Block.ok.part holds22_24 0 1466 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_22 86 3866) (Block.part data22_23 0 627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 86 3866 (by decide +kernel)) (Block.ok.part holds22_23 0 627 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_20 3622 329) (Block.add data22_21 (Block.part data22_22 0 86)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 3622 329 (by decide +kernel)) (Block.ok.add holds22_21 (Block.ok.part holds22_22 0 86 (by decide +kernel))))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_19 3339 612) (Block.part data22_20 0 3622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 3339 612 (by decide +kernel)) (Block.ok.part holds22_20 0 3622 (by decide +kernel)))
