module

public import PeakReview.Proofs.Edge16S110S012.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,167 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_26 2382 1575) (Block.part data7_27 0 3060))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_26 2382 1575 (by decide +kernel)) (Block.ok.part holds7_27 0 3060 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_25 1749 2207) (Block.part data7_26 0 2382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 1749 2207 (by decide +kernel)) (Block.ok.part holds7_26 0 2382 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_24 1111 2846) (Block.part data7_25 0 1749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 1111 2846 (by decide +kernel)) (Block.ok.part holds7_25 0 1749 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_23 524 3433) (Block.part data7_24 0 1111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 524 3433 (by decide +kernel)) (Block.ok.part holds7_24 0 1111 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_21 3851 106) (Block.add data7_22 (Block.part data7_23 0 524)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 3851 106 (by decide +kernel)) (Block.ok.add holds7_22 (Block.ok.part holds7_23 0 524 (by decide +kernel))))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_20 3303 653) (Block.part data7_21 0 3851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 3303 653 (by decide +kernel)) (Block.ok.part holds7_21 0 3851 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_19 2645 1312) (Block.part data7_20 0 3303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 2645 1312 (by decide +kernel)) (Block.ok.part holds7_20 0 3303 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_18 2029 1928) (Block.part data7_19 0 2645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 2029 1928 (by decide +kernel)) (Block.ok.part holds7_19 0 2645 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_17 1443 2514) (Block.part data7_18 0 2029))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 1443 2514 (by decide +kernel)) (Block.ok.part holds7_18 0 2029 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_16 843 3114) (Block.part data7_17 0 1443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 843 3114 (by decide +kernel)) (Block.ok.part holds7_17 0 1443 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_15 423 3533) (Block.part data7_16 0 843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 423 3533 (by decide +kernel)) (Block.ok.part holds7_16 0 843 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_13 3941 16) (Block.add data7_14 (Block.part data7_15 0 423)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 3941 16 (by decide +kernel)) (Block.ok.add holds7_14 (Block.ok.part holds7_15 0 423 (by decide +kernel))))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_12 3491 466) (Block.part data7_13 0 3941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 3491 466 (by decide +kernel)) (Block.ok.part holds7_13 0 3941 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_11 2951 1006) (Block.part data7_12 0 3491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 2951 1006 (by decide +kernel)) (Block.ok.part holds7_12 0 3491 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_10 2291 1665) (Block.part data7_11 0 2951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 2291 1665 (by decide +kernel)) (Block.ok.part holds7_11 0 2951 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_9 1729 2228) (Block.part data7_10 0 2291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 1729 2228 (by decide +kernel)) (Block.ok.part holds7_10 0 2291 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_8 1175 2782) (Block.part data7_9 0 1729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 1175 2782 (by decide +kernel)) (Block.ok.part holds7_9 0 1729 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_7 631 3326) (Block.part data7_8 0 1175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 631 3326 (by decide +kernel)) (Block.ok.part holds7_8 0 1175 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_6 120 3837) (Block.part data7_7 0 631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 120 3837 (by decide +kernel)) (Block.ok.part holds7_7 0 631 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 3396 561) (Block.add data7_5 (Block.part data7_6 0 120)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3396 561 (by decide +kernel)) (Block.ok.add holds7_5 (Block.ok.part holds7_6 0 120 (by decide +kernel))))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 2606 1351) (Block.part data7_4 0 3396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 2606 1351 (by decide +kernel)) (Block.ok.part holds7_4 0 3396 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 1787 2170) (Block.part data7_3 0 2606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1787 2170 (by decide +kernel)) (Block.ok.part holds7_3 0 2606 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 932 3025) (Block.part data7_2 0 1787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 932 3025 (by decide +kernel)) (Block.ok.part holds7_2 0 1787 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 932 (by decide +kernel)))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_29 2935 1093) data6_30)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_29 2935 1093 (by decide +kernel)) holds6_30)

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_28 1940 2088) (Block.part data6_29 0 2935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_28 1940 2088 (by decide +kernel)) (Block.ok.part holds6_29 0 2935 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_27 965 3063) (Block.part data6_28 0 1940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_27 965 3063 (by decide +kernel)) (Block.ok.part holds6_28 0 1940 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_25 3984 44) (Block.add data6_26 (Block.part data6_27 0 965)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 3984 44 (by decide +kernel)) (Block.ok.add holds6_26 (Block.ok.part holds6_27 0 965 (by decide +kernel))))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_24 2968 1060) (Block.part data6_25 0 3984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 2968 1060 (by decide +kernel)) (Block.ok.part holds6_25 0 3984 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_23 1947 2081) (Block.part data6_24 0 2968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 1947 2081 (by decide +kernel)) (Block.ok.part holds6_24 0 2968 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_22 1005 3023) (Block.part data6_23 0 1947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 1005 3023 (by decide +kernel)) (Block.ok.part holds6_23 0 1947 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_21 134 3894) (Block.part data6_22 0 1005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 134 3894 (by decide +kernel)) (Block.ok.part holds6_22 0 1005 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_19 3218 810) (Block.add data6_20 (Block.part data6_21 0 134)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 3218 810 (by decide +kernel)) (Block.ok.add holds6_20 (Block.ok.part holds6_21 0 134 (by decide +kernel))))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_18 2336 1692) (Block.part data6_19 0 3218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 2336 1692 (by decide +kernel)) (Block.ok.part holds6_19 0 3218 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_17 1548 2480) (Block.part data6_18 0 2336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 1548 2480 (by decide +kernel)) (Block.ok.part holds6_18 0 2336 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_16 694 3334) (Block.part data6_17 0 1548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 694 3334 (by decide +kernel)) (Block.ok.part holds6_17 0 1548 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_14 3844 184) (Block.add data6_15 (Block.part data6_16 0 694)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 3844 184 (by decide +kernel)) (Block.ok.add holds6_15 (Block.ok.part holds6_16 0 694 (by decide +kernel))))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_13 2930 1098) (Block.part data6_14 0 3844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 2930 1098 (by decide +kernel)) (Block.ok.part holds6_14 0 3844 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_12 1989 2039) (Block.part data6_13 0 2930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 1989 2039 (by decide +kernel)) (Block.ok.part holds6_13 0 2930 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_11 1068 2960) (Block.part data6_12 0 1989))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 1068 2960 (by decide +kernel)) (Block.ok.part holds6_12 0 1989 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_10 250 3778) (Block.part data6_11 0 1068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 250 3778 (by decide +kernel)) (Block.ok.part holds6_11 0 1068 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_8 3439 589) (Block.add data6_9 (Block.part data6_10 0 250)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 3439 589 (by decide +kernel)) (Block.ok.add holds6_9 (Block.ok.part holds6_10 0 250 (by decide +kernel))))
