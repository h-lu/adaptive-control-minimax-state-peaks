module

public import PeakReview.Proofs.Edge16S106.Part00041

/-! Terminal root 16. The kernel checks every transition on 168,681 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_22 3444 540) (Block.part data23_23 0 3905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 3444 540 (by decide +kernel)) (Block.ok.part holds23_23 0 3905 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_21 3007 976) (Block.part data23_22 0 3444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 3007 976 (by decide +kernel)) (Block.ok.part holds23_22 0 3444 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_20 2565 1419) (Block.part data23_21 0 3007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 2565 1419 (by decide +kernel)) (Block.ok.part holds23_21 0 3007 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_19 2159 1825) (Block.part data23_20 0 2565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 2159 1825 (by decide +kernel)) (Block.ok.part holds23_20 0 2565 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_18 1816 2167) (Block.part data23_19 0 2159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 1816 2167 (by decide +kernel)) (Block.ok.part holds23_19 0 2159 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_17 1621 2363) (Block.part data23_18 0 1816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 1621 2363 (by decide +kernel)) (Block.ok.part holds23_18 0 1816 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_16 1480 2503) (Block.part data23_17 0 1621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 1480 2503 (by decide +kernel)) (Block.ok.part holds23_17 0 1621 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_15 1430 2554) (Block.part data23_16 0 1480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 1430 2554 (by decide +kernel)) (Block.ok.part holds23_16 0 1480 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_14 1327 2657) (Block.part data23_15 0 1430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 1327 2657 (by decide +kernel)) (Block.ok.part holds23_15 0 1430 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_13 1384 2599) (Block.part data23_14 0 1327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 1384 2599 (by decide +kernel)) (Block.ok.part holds23_14 0 1327 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_12 1441 2543) (Block.part data23_13 0 1384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 1441 2543 (by decide +kernel)) (Block.ok.part holds23_13 0 1384 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_11 1480 2504) (Block.part data23_12 0 1441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 1480 2504 (by decide +kernel)) (Block.ok.part holds23_12 0 1441 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_10 1481 2502) (Block.part data23_11 0 1480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 1481 2502 (by decide +kernel)) (Block.ok.part holds23_11 0 1480 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_9 1432 2552) (Block.part data23_10 0 1481))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 1432 2552 (by decide +kernel)) (Block.ok.part holds23_10 0 1481 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_8 1496 2487) (Block.part data23_9 0 1432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 1496 2487 (by decide +kernel)) (Block.ok.part holds23_9 0 1432 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_7 1689 2295) (Block.part data23_8 0 1496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 1689 2295 (by decide +kernel)) (Block.ok.part holds23_8 0 1496 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_6 1802 2182) (Block.part data23_7 0 1689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 1802 2182 (by decide +kernel)) (Block.ok.part holds23_7 0 1689 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 1914 2069) (Block.part data23_6 0 1802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 1914 2069 (by decide +kernel)) (Block.ok.part holds23_6 0 1802 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 2026 1958) (Block.part data23_5 0 1914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 2026 1958 (by decide +kernel)) (Block.ok.part holds23_5 0 1914 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 2322 1662) (Block.part data23_4 0 2026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2322 1662 (by decide +kernel)) (Block.ok.part holds23_4 0 2026 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 2605 1378) (Block.part data23_3 0 2322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2605 1378 (by decide +kernel)) (Block.ok.part holds23_3 0 2322 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 3024 960) (Block.part data23_2 0 2605))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3024 960 (by decide +kernel)) (Block.ok.part holds23_2 0 2605 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3488 495) (Block.part data23_1 0 3024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3488 495 (by decide +kernel)) (Block.ok.part holds23_1 0 3024 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3488)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3488 (by decide +kernel))

theorem holds21_61 : Block.ok 16 data21_61 :=
  Block.pass (b := (Block.part data22_60 913 3100)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_60 913 3100 (by decide +kernel))

theorem holds21_60 : Block.ok 16 data21_60 :=
  Block.pass (b := (Block.add (Block.part data22_59 1771 2241) (Block.part data22_60 0 913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_59 1771 2241 (by decide +kernel)) (Block.ok.part holds22_60 0 913 (by decide +kernel)))

theorem holds21_59 : Block.ok 16 data21_59 :=
  Block.pass (b := (Block.add (Block.part data22_58 2348 1665) (Block.part data22_59 0 1771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_58 2348 1665 (by decide +kernel)) (Block.ok.part holds22_59 0 1771 (by decide +kernel)))

theorem holds21_58 : Block.ok 16 data21_58 :=
  Block.pass (b := (Block.add (Block.part data22_57 2973 1039) (Block.part data22_58 0 2348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_57 2973 1039 (by decide +kernel)) (Block.ok.part holds22_58 0 2348 (by decide +kernel)))

theorem holds21_57 : Block.ok 16 data21_57 :=
  Block.pass (b := (Block.add (Block.part data22_56 3622 391) (Block.part data22_57 0 2973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_56 3622 391 (by decide +kernel)) (Block.ok.part holds22_57 0 2973 (by decide +kernel)))

theorem holds21_56 : Block.ok 16 data21_56 :=
  Block.pass (b := (Block.part data22_56 266 3356)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_56 266 3356 (by decide +kernel))

theorem holds21_55 : Block.ok 16 data21_55 :=
  Block.pass (b := (Block.add (Block.part data22_55 610 3402) (Block.part data22_56 0 266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_55 610 3402 (by decide +kernel)) (Block.ok.part holds22_56 0 266 (by decide +kernel)))

theorem holds21_54 : Block.ok 16 data21_54 :=
  Block.pass (b := (Block.add (Block.part data22_54 742 3271) (Block.part data22_55 0 610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_54 742 3271 (by decide +kernel)) (Block.ok.part holds22_55 0 610 (by decide +kernel)))

theorem holds21_53 : Block.ok 16 data21_53 :=
  Block.pass (b := (Block.add (Block.part data22_53 990 3022) (Block.part data22_54 0 742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_53 990 3022 (by decide +kernel)) (Block.ok.part holds22_54 0 742 (by decide +kernel)))

theorem holds21_52 : Block.ok 16 data21_52 :=
  Block.pass (b := (Block.add (Block.part data22_52 1281 2732) (Block.part data22_53 0 990))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_52 1281 2732 (by decide +kernel)) (Block.ok.part holds22_53 0 990 (by decide +kernel)))

theorem holds21_51 : Block.ok 16 data21_51 :=
  Block.pass (b := (Block.add (Block.part data22_51 1401 2611) (Block.part data22_52 0 1281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_51 1401 2611 (by decide +kernel)) (Block.ok.part holds22_52 0 1281 (by decide +kernel)))

theorem holds21_50 : Block.ok 16 data21_50 :=
  Block.pass (b := (Block.add (Block.part data22_50 1433 2580) (Block.part data22_51 0 1401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_50 1433 2580 (by decide +kernel)) (Block.ok.part holds22_51 0 1401 (by decide +kernel)))

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.add (Block.part data22_49 1393 2619) (Block.part data22_50 0 1433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_49 1393 2619 (by decide +kernel)) (Block.ok.part holds22_50 0 1433 (by decide +kernel)))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.add (Block.part data22_48 1437 2576) (Block.part data22_49 0 1393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_48 1437 2576 (by decide +kernel)) (Block.ok.part holds22_49 0 1393 (by decide +kernel)))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part data22_47 1402 2610) (Block.part data22_48 0 1437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_47 1402 2610 (by decide +kernel)) (Block.ok.part holds22_48 0 1437 (by decide +kernel)))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_46 1271 2742) (Block.part data22_47 0 1402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_46 1271 2742 (by decide +kernel)) (Block.ok.part holds22_47 0 1402 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part data22_45 1094 2918) (Block.part data22_46 0 1271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_45 1094 2918 (by decide +kernel)) (Block.ok.part holds22_46 0 1271 (by decide +kernel)))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part data22_44 870 3143) (Block.part data22_45 0 1094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_44 870 3143 (by decide +kernel)) (Block.ok.part holds22_45 0 1094 (by decide +kernel)))
