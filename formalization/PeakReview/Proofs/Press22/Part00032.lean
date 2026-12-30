module

public import PeakReview.Proofs.Press22.Part00026

/-! Terminal root 22. The kernel checks every transition on 146,783 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds35_23 : Block.ok 22 data35_23 :=
  Block.pass (b := (Block.add (Block.part data36_20 1546 2480) (Block.part data36_21 0 1036))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_20 1546 2480 (by decide +kernel)) (Block.ok.part holds36_21 0 1036 (by decide +kernel)))

theorem holds35_22 : Block.ok 22 data35_22 :=
  Block.pass (b := (Block.add (Block.part data36_19 1734 2292) (Block.part data36_20 0 1546))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_19 1734 2292 (by decide +kernel)) (Block.ok.part holds36_20 0 1546 (by decide +kernel)))

theorem holds35_21 : Block.ok 22 data35_21 :=
  Block.pass (b := (Block.add (Block.part data36_18 1875 2151) (Block.part data36_19 0 1734))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_18 1875 2151 (by decide +kernel)) (Block.ok.part holds36_19 0 1734 (by decide +kernel)))

theorem holds35_20 : Block.ok 22 data35_20 :=
  Block.pass (b := (Block.add (Block.part data36_17 2082 1943) (Block.part data36_18 0 1875))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_17 2082 1943 (by decide +kernel)) (Block.ok.part holds36_18 0 1875 (by decide +kernel)))

theorem holds35_19 : Block.ok 22 data35_19 :=
  Block.pass (b := (Block.add (Block.part data36_16 2373 1653) (Block.part data36_17 0 2082))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_16 2373 1653 (by decide +kernel)) (Block.ok.part holds36_17 0 2082 (by decide +kernel)))

theorem holds35_18 : Block.ok 22 data35_18 :=
  Block.pass (b := (Block.add (Block.part data36_15 2831 1195) (Block.part data36_16 0 2373))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_15 2831 1195 (by decide +kernel)) (Block.ok.part holds36_16 0 2373 (by decide +kernel)))

theorem holds35_17 : Block.ok 22 data35_17 :=
  Block.pass (b := (Block.add (Block.part data36_14 3336 689) (Block.part data36_15 0 2831))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_14 3336 689 (by decide +kernel)) (Block.ok.part holds36_15 0 2831 (by decide +kernel)))

theorem holds35_16 : Block.ok 22 data35_16 :=
  Block.pass (b := (Block.add (Block.part data36_13 3956 70) (Block.part data36_14 0 3336))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_13 3956 70 (by decide +kernel)) (Block.ok.part holds36_14 0 3336 (by decide +kernel)))

theorem holds35_15 : Block.ok 22 data35_15 :=
  Block.pass (b := (Block.part data36_13 561 3395)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_13 561 3395 (by decide +kernel))

theorem holds35_14 : Block.ok 22 data35_14 :=
  Block.pass (b := (Block.add (Block.part data36_12 949 3077) (Block.part data36_13 0 561))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_12 949 3077 (by decide +kernel)) (Block.ok.part holds36_13 0 561 (by decide +kernel)))

theorem holds35_13 : Block.ok 22 data35_13 :=
  Block.pass (b := (Block.add (Block.part data36_11 1163 2863) (Block.part data36_12 0 949))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_11 1163 2863 (by decide +kernel)) (Block.ok.part holds36_12 0 949 (by decide +kernel)))

theorem holds35_12 : Block.ok 22 data35_12 :=
  Block.pass (b := (Block.add (Block.part data36_10 1473 2552) (Block.part data36_11 0 1163))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_10 1473 2552 (by decide +kernel)) (Block.ok.part holds36_11 0 1163 (by decide +kernel)))

theorem holds35_11 : Block.ok 22 data35_11 :=
  Block.pass (b := (Block.add (Block.part data36_9 1821 2205) (Block.part data36_10 0 1473))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_9 1821 2205 (by decide +kernel)) (Block.ok.part holds36_10 0 1473 (by decide +kernel)))

theorem holds35_10 : Block.ok 22 data35_10 :=
  Block.pass (b := (Block.add (Block.part data36_8 2219 1807) (Block.part data36_9 0 1821))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_8 2219 1807 (by decide +kernel)) (Block.ok.part holds36_9 0 1821 (by decide +kernel)))

theorem holds35_9 : Block.ok 22 data35_9 :=
  Block.pass (b := (Block.add (Block.part data36_7 2718 1307) (Block.part data36_8 0 2219))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_7 2718 1307 (by decide +kernel)) (Block.ok.part holds36_8 0 2219 (by decide +kernel)))

theorem holds35_8 : Block.ok 22 data35_8 :=
  Block.pass (b := (Block.add (Block.part data36_6 3226 800) (Block.part data36_7 0 2718))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_6 3226 800 (by decide +kernel)) (Block.ok.part holds36_7 0 2718 (by decide +kernel)))

theorem holds35_7 : Block.ok 22 data35_7 :=
  Block.pass (b := (Block.add (Block.part data36_5 3761 265) (Block.part data36_6 0 3226))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_5 3761 265 (by decide +kernel)) (Block.ok.part holds36_6 0 3226 (by decide +kernel)))

theorem holds35_6 : Block.ok 22 data35_6 :=
  Block.pass (b := (Block.part data36_5 332 3429)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_5 332 3429 (by decide +kernel))

theorem holds35_5 : Block.ok 22 data35_5 :=
  Block.pass (b := (Block.add (Block.part data36_4 883 3143) (Block.part data36_5 0 332))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_4 883 3143 (by decide +kernel)) (Block.ok.part holds36_5 0 332 (by decide +kernel)))

theorem holds35_4 : Block.ok 22 data35_4 :=
  Block.pass (b := (Block.add (Block.part data36_3 1516 2509) (Block.part data36_4 0 883))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_3 1516 2509 (by decide +kernel)) (Block.ok.part holds36_4 0 883 (by decide +kernel)))

theorem holds35_3 : Block.ok 22 data35_3 :=
  Block.pass (b := (Block.add (Block.part data36_2 2095 1931) (Block.part data36_3 0 1516))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_2 2095 1931 (by decide +kernel)) (Block.ok.part holds36_3 0 1516 (by decide +kernel)))

theorem holds35_2 : Block.ok 22 data35_2 :=
  Block.pass (b := (Block.add (Block.part data36_1 2640 1386) (Block.part data36_2 0 2095))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_1 2640 1386 (by decide +kernel)) (Block.ok.part holds36_2 0 2095 (by decide +kernel)))

theorem holds35_1 : Block.ok 22 data35_1 :=
  Block.pass (b := (Block.add (Block.part data36_0 3176 849) (Block.part data36_1 0 2640))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_0 3176 849 (by decide +kernel)) (Block.ok.part holds36_1 0 2640 (by decide +kernel)))

theorem holds35_0 : Block.ok 22 data35_0 :=
  Block.pass (b := (Block.part data36_0 0 3176)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_0 0 3176 (by decide +kernel))

theorem holds34_62 : Block.ok 22 data34_62 :=
  Block.pass (b := (Block.part data35_57 485 3602)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_57 485 3602 (by decide +kernel))

theorem holds34_61 : Block.ok 22 data34_61 :=
  Block.pass (b := (Block.add (Block.part data35_56 721 3365) (Block.part data35_57 0 485))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_56 721 3365 (by decide +kernel)) (Block.ok.part holds35_57 0 485 (by decide +kernel)))

theorem holds34_60 : Block.ok 22 data34_60 :=
  Block.pass (b := (Block.add (Block.part data35_55 921 3165) (Block.part data35_56 0 721))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_55 921 3165 (by decide +kernel)) (Block.ok.part holds35_56 0 721 (by decide +kernel)))

theorem holds34_59 : Block.ok 22 data34_59 :=
  Block.pass (b := (Block.add (Block.part data35_54 1072 3014) (Block.part data35_55 0 921))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_54 1072 3014 (by decide +kernel)) (Block.ok.part holds35_55 0 921 (by decide +kernel)))

theorem holds34_58 : Block.ok 22 data34_58 :=
  Block.pass (b := (Block.add (Block.part data35_53 1250 2837) (Block.part data35_54 0 1072))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_53 1250 2837 (by decide +kernel)) (Block.ok.part holds35_54 0 1072 (by decide +kernel)))

theorem holds34_57 : Block.ok 22 data34_57 :=
  Block.pass (b := (Block.add (Block.part data35_52 1708 2378) (Block.part data35_53 0 1250))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_52 1708 2378 (by decide +kernel)) (Block.ok.part holds35_53 0 1250 (by decide +kernel)))

theorem holds34_56 : Block.ok 22 data34_56 :=
  Block.pass (b := (Block.add (Block.part data35_51 1780 2306) (Block.part data35_52 0 1708))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_51 1780 2306 (by decide +kernel)) (Block.ok.part holds35_52 0 1708 (by decide +kernel)))

theorem holds34_55 : Block.ok 22 data34_55 :=
  Block.pass (b := (Block.add (Block.part data35_50 1694 2392) (Block.part data35_51 0 1780))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_50 1694 2392 (by decide +kernel)) (Block.ok.part holds35_51 0 1780 (by decide +kernel)))

theorem holds34_54 : Block.ok 22 data34_54 :=
  Block.pass (b := (Block.add (Block.part data35_49 1737 2349) (Block.part data35_50 0 1694))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_49 1737 2349 (by decide +kernel)) (Block.ok.part holds35_50 0 1694 (by decide +kernel)))

theorem holds34_53 : Block.ok 22 data34_53 :=
  Block.pass (b := (Block.add (Block.part data35_48 1846 2241) (Block.part data35_49 0 1737))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_48 1846 2241 (by decide +kernel)) (Block.ok.part holds35_49 0 1737 (by decide +kernel)))

theorem holds34_52 : Block.ok 22 data34_52 :=
  Block.pass (b := (Block.add (Block.part data35_47 1932 2154) (Block.part data35_48 0 1846))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_47 1932 2154 (by decide +kernel)) (Block.ok.part holds35_48 0 1846 (by decide +kernel)))

theorem holds34_51 : Block.ok 22 data34_51 :=
  Block.pass (b := (Block.add (Block.part data35_46 2272 1814) (Block.part data35_47 0 1932))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_46 2272 1814 (by decide +kernel)) (Block.ok.part holds35_47 0 1932 (by decide +kernel)))
