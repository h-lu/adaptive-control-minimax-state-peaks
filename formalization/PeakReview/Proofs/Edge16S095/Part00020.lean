module

public import PeakReview.Proofs.Edge16S095.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,455 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S095
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2469 1494) (Block.part data24_1 0 952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2469 1494 (by decide +kernel)) (Block.ok.part holds24_1 0 952 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2469)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2469 (by decide +kernel))

theorem holds22_47 : Block.ok 16 data22_47 :=
  Block.pass (b := (Block.add (Block.part data23_43 3393 574) data23_44)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_43 3393 574 (by decide +kernel)) holds23_44)

theorem holds22_46 : Block.ok 16 data22_46 :=
  Block.pass (b := (Block.add (Block.part data23_42 2805 1161) (Block.part data23_43 0 3393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_42 2805 1161 (by decide +kernel)) (Block.ok.part holds23_43 0 3393 (by decide +kernel)))

theorem holds22_45 : Block.ok 16 data22_45 :=
  Block.pass (b := (Block.add (Block.part data23_41 2377 1590) (Block.part data23_42 0 2805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_41 2377 1590 (by decide +kernel)) (Block.ok.part holds23_42 0 2805 (by decide +kernel)))

theorem holds22_44 : Block.ok 16 data22_44 :=
  Block.pass (b := (Block.add (Block.part data23_40 2154 1813) (Block.part data23_41 0 2377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_40 2154 1813 (by decide +kernel)) (Block.ok.part holds23_41 0 2377 (by decide +kernel)))

theorem holds22_43 : Block.ok 16 data22_43 :=
  Block.pass (b := (Block.add (Block.part data23_39 2010 1956) (Block.part data23_40 0 2154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_39 2010 1956 (by decide +kernel)) (Block.ok.part holds23_40 0 2154 (by decide +kernel)))

theorem holds22_42 : Block.ok 16 data22_42 :=
  Block.pass (b := (Block.add (Block.part data23_38 1784 2183) (Block.part data23_39 0 2010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_38 1784 2183 (by decide +kernel)) (Block.ok.part holds23_39 0 2010 (by decide +kernel)))

theorem holds22_41 : Block.ok 16 data22_41 :=
  Block.pass (b := (Block.add (Block.part data23_37 1358 2609) (Block.part data23_38 0 1784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_37 1358 2609 (by decide +kernel)) (Block.ok.part holds23_38 0 1784 (by decide +kernel)))

theorem holds22_40 : Block.ok 16 data22_40 :=
  Block.pass (b := (Block.add (Block.part data23_36 977 2989) (Block.part data23_37 0 1358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_36 977 2989 (by decide +kernel)) (Block.ok.part holds23_37 0 1358 (by decide +kernel)))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.add (Block.part data23_35 677 3290) (Block.part data23_36 0 977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_35 677 3290 (by decide +kernel)) (Block.ok.part holds23_36 0 977 (by decide +kernel)))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part data23_34 535 3432) (Block.part data23_35 0 677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_34 535 3432 (by decide +kernel)) (Block.ok.part holds23_35 0 677 (by decide +kernel)))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part data23_33 399 3567) (Block.part data23_34 0 535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_33 399 3567 (by decide +kernel)) (Block.ok.part holds23_34 0 535 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part data23_32 356 3611) (Block.part data23_33 0 399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_32 356 3611 (by decide +kernel)) (Block.ok.part holds23_33 0 399 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part data23_31 348 3619) (Block.part data23_32 0 356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 348 3619 (by decide +kernel)) (Block.ok.part holds23_32 0 356 (by decide +kernel)))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_30 193 3773) (Block.part data23_31 0 348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 193 3773 (by decide +kernel)) (Block.ok.part holds23_31 0 348 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part data23_29 1 3966) (Block.part data23_30 0 193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 1 3966 (by decide +kernel)) (Block.ok.part holds23_30 0 193 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_27 3771 195) (Block.add data23_28 (Block.part data23_29 0 1)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 3771 195 (by decide +kernel)) (Block.ok.add holds23_28 (Block.ok.part holds23_29 0 1 (by decide +kernel))))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_26 3547 420) (Block.part data23_27 0 3771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 3547 420 (by decide +kernel)) (Block.ok.part holds23_27 0 3771 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_25 3231 736) (Block.part data23_26 0 3547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 3231 736 (by decide +kernel)) (Block.ok.part holds23_26 0 3547 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_24 3119 847) (Block.part data23_25 0 3231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 3119 847 (by decide +kernel)) (Block.ok.part holds23_25 0 3231 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_23 3043 924) (Block.part data23_24 0 3119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 3043 924 (by decide +kernel)) (Block.ok.part holds23_24 0 3119 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_22 2928 1039) (Block.part data23_23 0 3043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 2928 1039 (by decide +kernel)) (Block.ok.part holds23_23 0 3043 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_21 2800 1166) (Block.part data23_22 0 2928))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 2800 1166 (by decide +kernel)) (Block.ok.part holds23_22 0 2928 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_20 2736 1231) (Block.part data23_21 0 2800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 2736 1231 (by decide +kernel)) (Block.ok.part holds23_21 0 2800 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_19 2698 1269) (Block.part data23_20 0 2736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 2698 1269 (by decide +kernel)) (Block.ok.part holds23_20 0 2736 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_18 2807 1159) (Block.part data23_19 0 2698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 2807 1159 (by decide +kernel)) (Block.ok.part holds23_19 0 2698 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_17 3090 877) (Block.part data23_18 0 2807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 3090 877 (by decide +kernel)) (Block.ok.part holds23_18 0 2807 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_16 3463 504) (Block.part data23_17 0 3090))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 3463 504 (by decide +kernel)) (Block.ok.part holds23_17 0 3090 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_15 3889 77) (Block.part data23_16 0 3463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 3889 77 (by decide +kernel)) (Block.ok.part holds23_16 0 3463 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.part data23_15 274 3615)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_15 274 3615 (by decide +kernel))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_14 803 3164) (Block.part data23_15 0 274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 803 3164 (by decide +kernel)) (Block.ok.part holds23_15 0 274 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_13 1354 2613) (Block.part data23_14 0 803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 1354 2613 (by decide +kernel)) (Block.ok.part holds23_14 0 803 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_12 2140 1826) (Block.part data23_13 0 1354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 2140 1826 (by decide +kernel)) (Block.ok.part holds23_13 0 1354 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_11 3164 803) (Block.part data23_12 0 2140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 3164 803 (by decide +kernel)) (Block.ok.part holds23_12 0 2140 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.part data23_11 5 3159)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_11 5 3159 (by decide +kernel))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_10 688 3279) (Block.part data23_11 0 5))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 688 3279 (by decide +kernel)) (Block.ok.part holds23_11 0 5 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_9 1241 2725) (Block.part data23_10 0 688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 1241 2725 (by decide +kernel)) (Block.ok.part holds23_10 0 688 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_8 2019 1948) (Block.part data23_9 0 1241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 2019 1948 (by decide +kernel)) (Block.ok.part holds23_9 0 1241 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_7 2751 1216) (Block.part data23_8 0 2019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 2751 1216 (by decide +kernel)) (Block.ok.part holds23_8 0 2019 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_6 3429 537) (Block.part data23_7 0 2751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 3429 537 (by decide +kernel)) (Block.ok.part holds23_7 0 2751 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.part data23_6 208 3221)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_6 208 3221 (by decide +kernel))
