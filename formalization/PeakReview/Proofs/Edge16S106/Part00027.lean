module

public import PeakReview.Proofs.Edge16S106.Part00020

/-! Terminal root 16. The kernel checks every transition on 168,192 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part data25_27 1785 2239) (Block.part data25_28 0 2875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_27 1785 2239 (by decide +kernel)) (Block.ok.part holds25_28 0 2875 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_26 670 3354) (Block.part data25_27 0 1785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_26 670 3354 (by decide +kernel)) (Block.ok.part holds25_27 0 1785 (by decide +kernel)))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_24 3513 511) (Block.add data25_25 (Block.part data25_26 0 670)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_24 3513 511 (by decide +kernel)) (Block.ok.add holds25_25 (Block.ok.part holds25_26 0 670 (by decide +kernel))))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_23 2380 1643) (Block.part data25_24 0 3513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_23 2380 1643 (by decide +kernel)) (Block.ok.part holds25_24 0 3513 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_22 1288 2736) (Block.part data25_23 0 2380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_22 1288 2736 (by decide +kernel)) (Block.ok.part holds25_23 0 2380 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_21 218 3806) (Block.part data25_22 0 1288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_21 218 3806 (by decide +kernel)) (Block.ok.part holds25_22 0 1288 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part data25_19 3136 888) (Block.add data25_20 (Block.part data25_21 0 218)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 3136 888 (by decide +kernel)) (Block.ok.add holds25_20 (Block.ok.part holds25_21 0 218 (by decide +kernel))))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_18 2193 1830) (Block.part data25_19 0 3136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_18 2193 1830 (by decide +kernel)) (Block.ok.part holds25_19 0 3136 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_17 1350 2674) (Block.part data25_18 0 2193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_17 1350 2674 (by decide +kernel)) (Block.ok.part holds25_18 0 2193 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_16 592 3432) (Block.part data25_17 0 1350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 592 3432 (by decide +kernel)) (Block.ok.part holds25_17 0 1350 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_15 36 3987) (Block.part data25_16 0 592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 36 3987 (by decide +kernel)) (Block.ok.part holds25_16 0 592 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_13 3342 682) (Block.add data25_14 (Block.part data25_15 0 36)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 3342 682 (by decide +kernel)) (Block.ok.add holds25_14 (Block.ok.part holds25_15 0 36 (by decide +kernel))))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_12 2786 1237) (Block.part data25_13 0 3342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 2786 1237 (by decide +kernel)) (Block.ok.part holds25_13 0 3342 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_11 2281 1743) (Block.part data25_12 0 2786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 2281 1743 (by decide +kernel)) (Block.ok.part holds25_12 0 2786 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_10 1790 2233) (Block.part data25_11 0 2281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 1790 2233 (by decide +kernel)) (Block.ok.part holds25_11 0 2281 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_9 1412 2612) (Block.part data25_10 0 1790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 1412 2612 (by decide +kernel)) (Block.ok.part holds25_10 0 1790 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_8 994 3030) (Block.part data25_9 0 1412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 994 3030 (by decide +kernel)) (Block.ok.part holds25_9 0 1412 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_7 539 3484) (Block.part data25_8 0 994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 539 3484 (by decide +kernel)) (Block.ok.part holds25_8 0 994 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_6 367 3657) (Block.part data25_7 0 539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 367 3657 (by decide +kernel)) (Block.ok.part holds25_7 0 539 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_5 372 3651) (Block.part data25_6 0 367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 372 3651 (by decide +kernel)) (Block.ok.part holds25_6 0 367 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_4 228 3796) (Block.part data25_5 0 372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 228 3796 (by decide +kernel)) (Block.ok.part holds25_5 0 372 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_3 226 3798) (Block.part data25_4 0 228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 226 3798 (by decide +kernel)) (Block.ok.part holds25_4 0 228 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_2 175 3848) (Block.part data25_3 0 226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 175 3848 (by decide +kernel)) (Block.ok.part holds25_3 0 226 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_1 103 3921) (Block.part data25_2 0 175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 103 3921 (by decide +kernel)) (Block.ok.part holds25_2 0 175 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 103 (by decide +kernel)))

theorem holds23_63 : Block.ok 16 data23_63 :=
  Block.pass (b := (Block.add (Block.part data24_66 3589 430) data24_67)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_66 3589 430 (by decide +kernel)) holds24_67)

theorem holds23_62 : Block.ok 16 data23_62 :=
  Block.pass (b := (Block.add (Block.part data24_65 3107 912) (Block.part data24_66 0 3589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_65 3107 912 (by decide +kernel)) (Block.ok.part holds24_66 0 3589 (by decide +kernel)))

theorem holds23_61 : Block.ok 16 data23_61 :=
  Block.pass (b := (Block.add (Block.part data24_64 2673 1346) (Block.part data24_65 0 3107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_64 2673 1346 (by decide +kernel)) (Block.ok.part holds24_65 0 3107 (by decide +kernel)))

theorem holds23_60 : Block.ok 16 data23_60 :=
  Block.pass (b := (Block.add (Block.part data24_63 2154 1865) (Block.part data24_64 0 2673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_63 2154 1865 (by decide +kernel)) (Block.ok.part holds24_64 0 2673 (by decide +kernel)))

theorem holds23_59 : Block.ok 16 data23_59 :=
  Block.pass (b := (Block.add (Block.part data24_62 1783 2235) (Block.part data24_63 0 2154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_62 1783 2235 (by decide +kernel)) (Block.ok.part holds24_63 0 2154 (by decide +kernel)))

theorem holds23_58 : Block.ok 16 data23_58 :=
  Block.pass (b := (Block.add (Block.part data24_61 1562 2457) (Block.part data24_62 0 1783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_61 1562 2457 (by decide +kernel)) (Block.ok.part holds24_62 0 1783 (by decide +kernel)))

theorem holds23_57 : Block.ok 16 data23_57 :=
  Block.pass (b := (Block.add (Block.part data24_60 1270 2749) (Block.part data24_61 0 1562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_60 1270 2749 (by decide +kernel)) (Block.ok.part holds24_61 0 1562 (by decide +kernel)))

theorem holds23_56 : Block.ok 16 data23_56 :=
  Block.pass (b := (Block.add (Block.part data24_59 831 3188) (Block.part data24_60 0 1270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_59 831 3188 (by decide +kernel)) (Block.ok.part holds24_60 0 1270 (by decide +kernel)))

theorem holds23_55 : Block.ok 16 data23_55 :=
  Block.pass (b := (Block.add (Block.part data24_58 346 3673) (Block.part data24_59 0 831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_58 346 3673 (by decide +kernel)) (Block.ok.part holds24_59 0 831 (by decide +kernel)))

theorem holds23_54 : Block.ok 16 data23_54 :=
  Block.pass (b := (Block.add (Block.part data24_56 3887 131) (Block.add data24_57 (Block.part data24_58 0 346)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_56 3887 131 (by decide +kernel)) (Block.ok.add holds24_57 (Block.ok.part holds24_58 0 346 (by decide +kernel))))

theorem holds23_53 : Block.ok 16 data23_53 :=
  Block.pass (b := (Block.add (Block.part data24_55 3299 720) (Block.part data24_56 0 3887))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_55 3299 720 (by decide +kernel)) (Block.ok.part holds24_56 0 3887 (by decide +kernel)))

theorem holds23_52 : Block.ok 16 data23_52 :=
  Block.pass (b := (Block.add (Block.part data24_54 2639 1380) (Block.part data24_55 0 3299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_54 2639 1380 (by decide +kernel)) (Block.ok.part holds24_55 0 3299 (by decide +kernel)))

theorem holds23_51 : Block.ok 16 data23_51 :=
  Block.pass (b := (Block.add (Block.part data24_53 1826 2193) (Block.part data24_54 0 2639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_53 1826 2193 (by decide +kernel)) (Block.ok.part holds24_54 0 2639 (by decide +kernel)))

theorem holds23_50 : Block.ok 16 data23_50 :=
  Block.pass (b := (Block.add (Block.part data24_52 1294 2725) (Block.part data24_53 0 1826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_52 1294 2725 (by decide +kernel)) (Block.ok.part holds24_53 0 1826 (by decide +kernel)))

theorem holds23_49 : Block.ok 16 data23_49 :=
  Block.pass (b := (Block.add (Block.part data24_51 654 3364) (Block.part data24_52 0 1294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_51 654 3364 (by decide +kernel)) (Block.ok.part holds24_52 0 1294 (by decide +kernel)))

theorem holds23_48 : Block.ok 16 data23_48 :=
  Block.pass (b := (Block.add (Block.part data24_49 4018 1) (Block.add data24_50 (Block.part data24_51 0 654)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_49 4018 1 (by decide +kernel)) (Block.ok.add holds24_50 (Block.ok.part holds24_51 0 654 (by decide +kernel))))

theorem holds23_47 : Block.ok 16 data23_47 :=
  Block.pass (b := (Block.add (Block.part data24_48 3598 421) (Block.part data24_49 0 4018))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_48 3598 421 (by decide +kernel)) (Block.ok.part holds24_49 0 4018 (by decide +kernel)))
