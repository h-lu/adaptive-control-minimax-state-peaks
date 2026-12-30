module

public import PeakReview.Proofs.Edge16S107S007.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,840 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_2 1941 1963) (Block.part data9_3 0 90))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1941 1963 (by decide +kernel)) (Block.ok.part holds9_3 0 90 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_1 3865 40) (Block.part data9_2 0 1941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 3865 40 (by decide +kernel)) (Block.ok.part holds9_2 0 1941 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_1 1908 1957)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 1908 1957 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_0 3712 192) (Block.part data9_1 0 1908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 3712 192 (by decide +kernel)) (Block.ok.part holds9_1 0 1908 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 1808 1904)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 1808 1904 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1808)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1808 (by decide +kernel))

theorem holds7_29 : Block.ok 16 data7_29 :=
  Block.pass (b := (Block.part data8_22 875 3063)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_22 875 3063 (by decide +kernel))

theorem holds7_28 : Block.ok 16 data7_28 :=
  Block.pass (b := (Block.add (Block.part data8_21 1866 2072) (Block.part data8_22 0 875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 1866 2072 (by decide +kernel)) (Block.ok.part holds8_22 0 875 (by decide +kernel)))

theorem holds7_27 : Block.ok 16 data7_27 :=
  Block.pass (b := (Block.add (Block.part data8_20 2983 955) (Block.part data8_21 0 1866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 2983 955 (by decide +kernel)) (Block.ok.part holds8_21 0 1866 (by decide +kernel)))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.part data8_20 226 2757)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_20 226 2757 (by decide +kernel))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_19 1103 2835) (Block.part data8_20 0 226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 1103 2835 (by decide +kernel)) (Block.ok.part holds8_20 0 226 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_18 2044 1894) (Block.part data8_19 0 1103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 2044 1894 (by decide +kernel)) (Block.ok.part holds8_19 0 1103 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_17 2790 1148) (Block.part data8_18 0 2044))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 2790 1148 (by decide +kernel)) (Block.ok.part holds8_18 0 2044 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_16 3585 353) (Block.part data8_17 0 2790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 3585 353 (by decide +kernel)) (Block.ok.part holds8_17 0 2790 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.part data8_16 389 3196)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_16 389 3196 (by decide +kernel))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_15 1071 2867) (Block.part data8_16 0 389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 1071 2867 (by decide +kernel)) (Block.ok.part holds8_16 0 389 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_14 1710 2228) (Block.part data8_15 0 1071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 1710 2228 (by decide +kernel)) (Block.ok.part holds8_15 0 1071 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_13 2757 1181) (Block.part data8_14 0 1710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 2757 1181 (by decide +kernel)) (Block.ok.part holds8_14 0 1710 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_12 3652 286) (Block.part data8_13 0 2757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 3652 286 (by decide +kernel)) (Block.ok.part holds8_13 0 2757 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.part data8_12 758 2894)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_12 758 2894 (by decide +kernel))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_11 1817 2120) (Block.part data8_12 0 758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 1817 2120 (by decide +kernel)) (Block.ok.part holds8_12 0 758 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_10 2884 1054) (Block.part data8_11 0 1817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 2884 1054 (by decide +kernel)) (Block.ok.part holds8_11 0 1817 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.part data8_10 96 2788)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_10 96 2788 (by decide +kernel))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_9 1227 2711) (Block.part data8_10 0 96))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 1227 2711 (by decide +kernel)) (Block.ok.part holds8_10 0 96 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_8 2113 1825) (Block.part data8_9 0 1227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 2113 1825 (by decide +kernel)) (Block.ok.part holds8_9 0 1227 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_7 3092 846) (Block.part data8_8 0 2113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 3092 846 (by decide +kernel)) (Block.ok.part holds8_8 0 2113 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.part data8_7 4 3088)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_7 4 3088 (by decide +kernel))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_6 680 3258) (Block.part data8_7 0 4))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 680 3258 (by decide +kernel)) (Block.ok.part holds8_7 0 4 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_5 1306 2632) (Block.part data8_6 0 680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 1306 2632 (by decide +kernel)) (Block.ok.part holds8_6 0 680 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_4 1791 2147) (Block.part data8_5 0 1306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1791 2147 (by decide +kernel)) (Block.ok.part holds8_5 0 1306 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_3 2477 1461) (Block.part data8_4 0 1791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2477 1461 (by decide +kernel)) (Block.ok.part holds8_4 0 1791 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_2 3245 693) (Block.part data8_3 0 2477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 3245 693 (by decide +kernel)) (Block.ok.part holds8_3 0 2477 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_2 332 2913)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 332 2913 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 1381 2557) (Block.part data8_2 0 332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1381 2557 (by decide +kernel)) (Block.ok.part holds8_2 0 332 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2509 1428) (Block.part data8_1 0 1381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2509 1428 (by decide +kernel)) (Block.ok.part holds8_1 0 1381 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2509)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2509 (by decide +kernel))

theorem holds6_29 : Block.ok 16 data6_29 :=
  Block.pass (b := (Block.part data7_29 70 3910)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_29 70 3910 (by decide +kernel))

theorem holds6_28 : Block.ok 16 data6_28 :=
  Block.pass (b := (Block.add (Block.part data7_28 211 3768) (Block.part data7_29 0 70))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_28 211 3768 (by decide +kernel)) (Block.ok.part holds7_29 0 70 (by decide +kernel)))

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.add (Block.part data7_27 399 3580) (Block.part data7_28 0 211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_27 399 3580 (by decide +kernel)) (Block.ok.part holds7_28 0 211 (by decide +kernel)))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_26 717 3262) (Block.part data7_27 0 399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_26 717 3262 (by decide +kernel)) (Block.ok.part holds7_27 0 399 (by decide +kernel)))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_25 935 3045) (Block.part data7_26 0 717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 935 3045 (by decide +kernel)) (Block.ok.part holds7_26 0 717 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_24 1051 2928) (Block.part data7_25 0 935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 1051 2928 (by decide +kernel)) (Block.ok.part holds7_25 0 935 (by decide +kernel)))
