module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S104S004.Data

/-! Terminal root 16. The kernel checks every transition on 160,653 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 907 793)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 907 793 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 907)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 907 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_1 1958 1103)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1958 1103 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 1132 826)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1132 826 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 2780 281) (Block.part data10_1 0 1132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2780 281 (by decide +kernel)) (Block.ok.part holds10_1 0 1132 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1458 1322)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1458 1322 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1458)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1458 (by decide +kernel))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.part data9_4 1296 2185)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 1296 2185 (by decide +kernel))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_3 2853 628) (Block.part data9_4 0 1296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2853 628 (by decide +kernel)) (Block.ok.part holds9_4 0 1296 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.part data9_3 1093 1760)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 1093 1760 (by decide +kernel))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_2 2797 684) (Block.part data9_3 0 1093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2797 684 (by decide +kernel)) (Block.ok.part holds9_3 0 1093 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_2 817 1980)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 817 1980 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 2169 1312) (Block.part data9_2 0 817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2169 1312 (by decide +kernel)) (Block.ok.part holds9_2 0 817 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_1 372 1797)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 372 1797 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2075 1406) (Block.part data9_1 0 372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2075 1406 (by decide +kernel)) (Block.ok.part holds9_1 0 372 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2075)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2075 (by decide +kernel))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.part data8_8 853 2947)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_8 853 2947 (by decide +kernel))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_7 1941 1859) (Block.part data8_8 0 853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 1941 1859 (by decide +kernel)) (Block.ok.part holds8_8 0 853 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_6 3081 718) (Block.part data8_7 0 1941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 3081 718 (by decide +kernel)) (Block.ok.part holds8_7 0 1941 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.part data8_6 533 2548)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_6 533 2548 (by decide +kernel))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_5 1803 1997) (Block.part data8_6 0 533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 1803 1997 (by decide +kernel)) (Block.ok.part holds8_6 0 533 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_4 2885 915) (Block.part data8_5 0 1803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 2885 915 (by decide +kernel)) (Block.ok.part holds8_5 0 1803 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.part data8_4 94 2791)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_4 94 2791 (by decide +kernel))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_3 982 2817) (Block.part data8_4 0 94))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 982 2817 (by decide +kernel)) (Block.ok.part holds8_4 0 94 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_2 2039 1761) (Block.part data8_3 0 982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2039 1761 (by decide +kernel)) (Block.ok.part holds8_3 0 982 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_1 3466 334) (Block.part data8_2 0 2039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3466 334 (by decide +kernel)) (Block.ok.part holds8_2 0 2039 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 1202 2264)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1202 2264 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2539 1260) (Block.part data8_1 0 1202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2539 1260 (by decide +kernel)) (Block.ok.part holds8_1 0 1202 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2539)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2539 (by decide +kernel))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.part data7_12 809 3136)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_12 809 3136 (by decide +kernel))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_11 1759 2185) (Block.part data7_12 0 809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 1759 2185 (by decide +kernel)) (Block.ok.part holds7_12 0 809 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_10 2899 1045) (Block.part data7_11 0 1759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 2899 1045 (by decide +kernel)) (Block.ok.part holds7_11 0 1759 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.part data7_10 158 2741)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_10 158 2741 (by decide +kernel))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_9 1268 2677) (Block.part data7_10 0 158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 1268 2677 (by decide +kernel)) (Block.ok.part holds7_10 0 158 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_8 2511 1433) (Block.part data7_9 0 1268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2511 1433 (by decide +kernel)) (Block.ok.part holds7_9 0 1268 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_7 3782 162) (Block.part data7_8 0 2511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3782 162 (by decide +kernel)) (Block.ok.part holds7_8 0 2511 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.part data7_7 1076 2706)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_7 1076 2706 (by decide +kernel))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_6 2123 1822) (Block.part data7_7 0 1076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2123 1822 (by decide +kernel)) (Block.ok.part holds7_7 0 1076 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_5 2963 981) (Block.part data7_6 0 2123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2963 981 (by decide +kernel)) (Block.ok.part holds7_6 0 2123 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_4 3775 169) (Block.part data7_5 0 2963))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3775 169 (by decide +kernel)) (Block.ok.part holds7_5 0 2963 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.part data7_4 702 3073)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 702 3073 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_3 1667 2278) (Block.part data7_4 0 702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1667 2278 (by decide +kernel)) (Block.ok.part holds7_4 0 702 (by decide +kernel)))
