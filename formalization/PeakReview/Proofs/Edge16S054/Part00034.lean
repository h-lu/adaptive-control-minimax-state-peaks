module

public import PeakReview.Proofs.Edge16S054.Part00027

/-! Terminal root 16. The kernel checks every transition on 166,551 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S054
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_17 1328 2669) (Block.part data23_18 0 1053))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 1328 2669 (by decide +kernel)) (Block.ok.part holds23_18 0 1053 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_16 1702 2296) (Block.part data23_17 0 1328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 1702 2296 (by decide +kernel)) (Block.ok.part holds23_17 0 1328 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_15 2151 1847) (Block.part data23_16 0 1702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 2151 1847 (by decide +kernel)) (Block.ok.part holds23_16 0 1702 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_14 2792 1206) (Block.part data23_15 0 2151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 2792 1206 (by decide +kernel)) (Block.ok.part holds23_15 0 2151 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_13 3436 562) (Block.part data23_14 0 2792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 3436 562 (by decide +kernel)) (Block.ok.part holds23_14 0 2792 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_12 3744 254) (Block.part data23_13 0 3436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 3744 254 (by decide +kernel)) (Block.ok.part holds23_13 0 3436 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_11 3956 41) (Block.part data23_12 0 3744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 3956 41 (by decide +kernel)) (Block.ok.part holds23_12 0 3744 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.part data23_11 146 3810)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_11 146 3810 (by decide +kernel))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_10 534 3464) (Block.part data23_11 0 146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 534 3464 (by decide +kernel)) (Block.ok.part holds23_11 0 146 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_9 915 3083) (Block.part data23_10 0 534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 915 3083 (by decide +kernel)) (Block.ok.part holds23_10 0 534 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_8 1241 2757) (Block.part data23_9 0 915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 1241 2757 (by decide +kernel)) (Block.ok.part holds23_9 0 915 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_7 1742 2256) (Block.part data23_8 0 1241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 1742 2256 (by decide +kernel)) (Block.ok.part holds23_8 0 1241 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_6 2420 1578) (Block.part data23_7 0 1742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 2420 1578 (by decide +kernel)) (Block.ok.part holds23_7 0 1742 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_5 2943 1054) (Block.part data23_6 0 2420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2943 1054 (by decide +kernel)) (Block.ok.part holds23_6 0 2420 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_4 3613 385) (Block.part data23_5 0 2943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3613 385 (by decide +kernel)) (Block.ok.part holds23_5 0 2943 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.part data23_4 409 3204)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_4 409 3204 (by decide +kernel))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 1716 2282) (Block.part data23_4 0 409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 1716 2282 (by decide +kernel)) (Block.ok.part holds23_4 0 409 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 2849 1149) (Block.part data23_3 0 1716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2849 1149 (by decide +kernel)) (Block.ok.part holds23_3 0 1716 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_1 3994 4) (Block.part data23_2 0 2849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3994 4 (by decide +kernel)) (Block.ok.part holds23_2 0 2849 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.part data23_1 1169 2825)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 1169 2825 (by decide +kernel))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2500 1497) (Block.part data23_1 0 1169))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2500 1497 (by decide +kernel)) (Block.ok.part holds23_1 0 1169 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2500)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2500 (by decide +kernel))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.part data22_33 1530 2458)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_33 1530 2458 (by decide +kernel))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_32 2846 1142) (Block.part data22_33 0 1530))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 2846 1142 (by decide +kernel)) (Block.ok.part holds22_33 0 1530 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_31 3854 134) (Block.part data22_32 0 2846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 3854 134 (by decide +kernel)) (Block.ok.part holds22_32 0 2846 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.part data22_31 659 3195)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_31 659 3195 (by decide +kernel))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_30 1456 2532) (Block.part data22_31 0 659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 1456 2532 (by decide +kernel)) (Block.ok.part holds22_31 0 659 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_29 2609 1379) (Block.part data22_30 0 1456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 2609 1379 (by decide +kernel)) (Block.ok.part holds22_30 0 1456 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_28 3557 431) (Block.part data22_29 0 2609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 3557 431 (by decide +kernel)) (Block.ok.part holds22_29 0 2609 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.part data22_28 210 3347)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_28 210 3347 (by decide +kernel))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_27 684 3303) (Block.part data22_28 0 210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 684 3303 (by decide +kernel)) (Block.ok.part holds22_28 0 210 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_26 1092 2896) (Block.part data22_27 0 684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 1092 2896 (by decide +kernel)) (Block.ok.part holds22_27 0 684 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_25 1870 2118) (Block.part data22_26 0 1092))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 1870 2118 (by decide +kernel)) (Block.ok.part holds22_26 0 1092 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_24 2514 1474) (Block.part data22_25 0 1870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 2514 1474 (by decide +kernel)) (Block.ok.part holds22_25 0 1870 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_23 3114 874) (Block.part data22_24 0 2514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 3114 874 (by decide +kernel)) (Block.ok.part holds22_24 0 2514 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_22 3881 107) (Block.part data22_23 0 3114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 3881 107 (by decide +kernel)) (Block.ok.part holds22_23 0 3114 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.part data22_22 633 3248)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_22 633 3248 (by decide +kernel))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_21 1318 2670) (Block.part data22_22 0 633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 1318 2670 (by decide +kernel)) (Block.ok.part holds22_22 0 633 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_20 1776 2211) (Block.part data22_21 0 1318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 1776 2211 (by decide +kernel)) (Block.ok.part holds22_21 0 1318 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_19 2206 1782) (Block.part data22_20 0 1776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 2206 1782 (by decide +kernel)) (Block.ok.part holds22_20 0 1776 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_18 2873 1115) (Block.part data22_19 0 2206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 2873 1115 (by decide +kernel)) (Block.ok.part holds22_19 0 2206 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_17 3657 331) (Block.part data22_18 0 2873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 3657 331 (by decide +kernel)) (Block.ok.part holds22_18 0 2873 (by decide +kernel)))
