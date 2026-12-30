module

public import PeakReview.Proofs.Edge16S090.Part00034

/-! Terminal root 16. The kernel checks every transition on 167,293 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_27 1777 2251) (Block.part data23_28 0 1872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 1777 2251 (by decide +kernel)) (Block.ok.part holds23_28 0 1872 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_26 1785 2242) (Block.part data23_27 0 1777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 1785 2242 (by decide +kernel)) (Block.ok.part holds23_27 0 1777 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_25 1823 2204) (Block.part data23_26 0 1785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 1823 2204 (by decide +kernel)) (Block.ok.part holds23_26 0 1785 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_24 1891 2136) (Block.part data23_25 0 1823))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 1891 2136 (by decide +kernel)) (Block.ok.part holds23_25 0 1823 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_23 1986 2041) (Block.part data23_24 0 1891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 1986 2041 (by decide +kernel)) (Block.ok.part holds23_24 0 1891 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_22 2098 1930) (Block.part data23_23 0 1986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 2098 1930 (by decide +kernel)) (Block.ok.part holds23_23 0 1986 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_21 2194 1833) (Block.part data23_22 0 2098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 2194 1833 (by decide +kernel)) (Block.ok.part holds23_22 0 2098 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_20 2350 1677) (Block.part data23_21 0 2194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 2350 1677 (by decide +kernel)) (Block.ok.part holds23_21 0 2194 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_19 2393 1634) (Block.part data23_20 0 2350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 2393 1634 (by decide +kernel)) (Block.ok.part holds23_20 0 2350 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_18 2486 1541) (Block.part data23_19 0 2393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 2486 1541 (by decide +kernel)) (Block.ok.part holds23_19 0 2393 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_17 2401 1626) (Block.part data23_18 0 2486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 2401 1626 (by decide +kernel)) (Block.ok.part holds23_18 0 2486 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_16 2438 1590) (Block.part data23_17 0 2401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 2438 1590 (by decide +kernel)) (Block.ok.part holds23_17 0 2401 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_15 2588 1439) (Block.part data23_16 0 2438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 2588 1439 (by decide +kernel)) (Block.ok.part holds23_16 0 2438 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_14 2567 1460) (Block.part data23_15 0 2588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 2567 1460 (by decide +kernel)) (Block.ok.part holds23_15 0 2588 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_13 2539 1488) (Block.part data23_14 0 2567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 2539 1488 (by decide +kernel)) (Block.ok.part holds23_14 0 2567 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_12 2472 1555) (Block.part data23_13 0 2539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 2472 1555 (by decide +kernel)) (Block.ok.part holds23_13 0 2539 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_11 2418 1610) (Block.part data23_12 0 2472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 2418 1610 (by decide +kernel)) (Block.ok.part holds23_12 0 2472 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_10 2400 1627) (Block.part data23_11 0 2418))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 2400 1627 (by decide +kernel)) (Block.ok.part holds23_11 0 2418 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_9 2393 1634) (Block.part data23_10 0 2400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 2393 1634 (by decide +kernel)) (Block.ok.part holds23_10 0 2400 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_8 2413 1614) (Block.part data23_9 0 2393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 2413 1614 (by decide +kernel)) (Block.ok.part holds23_9 0 2393 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_7 2492 1535) (Block.part data23_8 0 2413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 2492 1535 (by decide +kernel)) (Block.ok.part holds23_8 0 2413 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_6 2541 1486) (Block.part data23_7 0 2492))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 2541 1486 (by decide +kernel)) (Block.ok.part holds23_7 0 2492 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 2538 1490) (Block.part data23_6 0 2541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2538 1490 (by decide +kernel)) (Block.ok.part holds23_6 0 2541 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 2651 1376) (Block.part data23_5 0 2538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 2651 1376 (by decide +kernel)) (Block.ok.part holds23_5 0 2538 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 2853 1174) (Block.part data23_4 0 2651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2853 1174 (by decide +kernel)) (Block.ok.part holds23_4 0 2651 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 2955 1072) (Block.part data23_3 0 2853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2955 1072 (by decide +kernel)) (Block.ok.part holds23_3 0 2853 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 3247 780) (Block.part data23_2 0 2955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3247 780 (by decide +kernel)) (Block.ok.part holds23_2 0 2955 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3605 422) (Block.part data23_1 0 3247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3605 422 (by decide +kernel)) (Block.ok.part holds23_1 0 3247 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3605)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3605 (by decide +kernel))

theorem holds21_57 : Block.ok 16 data21_57 :=
  Block.pass (b := (Block.part data22_55 545 3444)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_55 545 3444 (by decide +kernel))

theorem holds21_56 : Block.ok 16 data21_56 :=
  Block.pass (b := (Block.add (Block.part data22_54 932 3056) (Block.part data22_55 0 545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_54 932 3056 (by decide +kernel)) (Block.ok.part holds22_55 0 545 (by decide +kernel)))

theorem holds21_55 : Block.ok 16 data21_55 :=
  Block.pass (b := (Block.add (Block.part data22_53 1333 2655) (Block.part data22_54 0 932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_53 1333 2655 (by decide +kernel)) (Block.ok.part holds22_54 0 932 (by decide +kernel)))

theorem holds21_54 : Block.ok 16 data21_54 :=
  Block.pass (b := (Block.add (Block.part data22_52 1698 2291) (Block.part data22_53 0 1333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_52 1698 2291 (by decide +kernel)) (Block.ok.part holds22_53 0 1333 (by decide +kernel)))

theorem holds21_53 : Block.ok 16 data21_53 :=
  Block.pass (b := (Block.add (Block.part data22_51 2232 1756) (Block.part data22_52 0 1698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_51 2232 1756 (by decide +kernel)) (Block.ok.part holds22_52 0 1698 (by decide +kernel)))

theorem holds21_52 : Block.ok 16 data21_52 :=
  Block.pass (b := (Block.add (Block.part data22_50 2713 1275) (Block.part data22_51 0 2232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_50 2713 1275 (by decide +kernel)) (Block.ok.part holds22_51 0 2232 (by decide +kernel)))

theorem holds21_51 : Block.ok 16 data21_51 :=
  Block.pass (b := (Block.add (Block.part data22_49 3107 882) (Block.part data22_50 0 2713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_49 3107 882 (by decide +kernel)) (Block.ok.part holds22_50 0 2713 (by decide +kernel)))

theorem holds21_50 : Block.ok 16 data21_50 :=
  Block.pass (b := (Block.add (Block.part data22_48 3437 551) (Block.part data22_49 0 3107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_48 3437 551 (by decide +kernel)) (Block.ok.part holds22_49 0 3107 (by decide +kernel)))

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.add (Block.part data22_47 3763 225) (Block.part data22_48 0 3437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_47 3763 225 (by decide +kernel)) (Block.ok.part holds22_48 0 3437 (by decide +kernel)))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.part data22_47 30 3733)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_47 30 3733 (by decide +kernel))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part data22_46 191 3798) (Block.part data22_47 0 30))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_46 191 3798 (by decide +kernel)) (Block.ok.part holds22_47 0 30 (by decide +kernel)))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_45 492 3496) (Block.part data22_46 0 191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_45 492 3496 (by decide +kernel)) (Block.ok.part holds22_46 0 191 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part data22_44 1100 2888) (Block.part data22_45 0 492))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_44 1100 2888 (by decide +kernel)) (Block.ok.part holds22_45 0 492 (by decide +kernel)))
