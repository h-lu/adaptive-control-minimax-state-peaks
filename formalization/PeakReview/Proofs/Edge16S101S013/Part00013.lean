module

public import PeakReview.Proofs.Edge16S101S013.Part00006

/-! Terminal root 16. The kernel checks every transition on 167,576 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_6 457 3571) (Block.part data11_7 0 47))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 457 3571 (by decide +kernel)) (Block.ok.part holds11_7 0 47 (by decide +kernel)))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_5 1502 2527) (Block.part data11_6 0 457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 1502 2527 (by decide +kernel)) (Block.ok.part holds11_6 0 457 (by decide +kernel)))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_4 2290 1739) (Block.part data11_5 0 1502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 2290 1739 (by decide +kernel)) (Block.ok.part holds11_5 0 1502 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_3 3311 718) (Block.part data11_4 0 2290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3311 718 (by decide +kernel)) (Block.ok.part holds11_4 0 2290 (by decide +kernel)))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.part data11_3 163 3148)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 163 3148 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_2 1672 2357) (Block.part data11_3 0 163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 1672 2357 (by decide +kernel)) (Block.ok.part holds11_3 0 163 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 2812 1217) (Block.part data11_2 0 1672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2812 1217 (by decide +kernel)) (Block.ok.part holds11_2 0 1672 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 378 2434)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 378 2434 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 2135 1893) (Block.part data11_1 0 378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2135 1893 (by decide +kernel)) (Block.ok.part holds11_1 0 378 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 2135)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 2135 (by decide +kernel))

theorem holds9_25 : Block.ok 16 data9_25 :=
  Block.pass (b := (Block.part data10_16 1457 2571)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_16 1457 2571 (by decide +kernel))

theorem holds9_24 : Block.ok 16 data9_24 :=
  Block.pass (b := (Block.add (Block.part data10_15 2674 1353) (Block.part data10_16 0 1457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 2674 1353 (by decide +kernel)) (Block.ok.part holds10_16 0 1457 (by decide +kernel)))

theorem holds9_23 : Block.ok 16 data9_23 :=
  Block.pass (b := (Block.add (Block.part data10_14 3829 198) (Block.part data10_15 0 2674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 3829 198 (by decide +kernel)) (Block.ok.part holds10_15 0 2674 (by decide +kernel)))

theorem holds9_22 : Block.ok 16 data9_22 :=
  Block.pass (b := (Block.part data10_14 872 2957)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_14 872 2957 (by decide +kernel))

theorem holds9_21 : Block.ok 16 data9_21 :=
  Block.pass (b := (Block.add (Block.part data10_13 2034 1993) (Block.part data10_14 0 872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 2034 1993 (by decide +kernel)) (Block.ok.part holds10_14 0 872 (by decide +kernel)))

theorem holds9_20 : Block.ok 16 data9_20 :=
  Block.pass (b := (Block.add (Block.part data10_12 3437 590) (Block.part data10_13 0 2034))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 3437 590 (by decide +kernel)) (Block.ok.part holds10_13 0 2034 (by decide +kernel)))

theorem holds9_19 : Block.ok 16 data9_19 :=
  Block.pass (b := (Block.part data10_12 674 2763)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_12 674 2763 (by decide +kernel))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.add (Block.part data10_11 1829 2199) (Block.part data10_12 0 674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 1829 2199 (by decide +kernel)) (Block.ok.part holds10_12 0 674 (by decide +kernel)))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.add (Block.part data10_10 2868 1159) (Block.part data10_11 0 1829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 2868 1159 (by decide +kernel)) (Block.ok.part holds10_11 0 1829 (by decide +kernel)))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_9 3921 106) (Block.part data10_10 0 2868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 3921 106 (by decide +kernel)) (Block.ok.part holds10_10 0 2868 (by decide +kernel)))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.part data10_9 986 2935)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_9 986 2935 (by decide +kernel))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_8 2250 1777) (Block.part data10_9 0 986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 2250 1777 (by decide +kernel)) (Block.ok.part holds10_9 0 986 (by decide +kernel)))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_7 3884 143) (Block.part data10_8 0 2250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3884 143 (by decide +kernel)) (Block.ok.part holds10_8 0 2250 (by decide +kernel)))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.part data10_7 1369 2515)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 1369 2515 (by decide +kernel))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_6 2669 1358) (Block.part data10_7 0 1369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 2669 1358 (by decide +kernel)) (Block.ok.part holds10_7 0 1369 (by decide +kernel)))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.part data10_6 72 2597)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 72 2597 (by decide +kernel))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_5 1470 2558) (Block.part data10_6 0 72))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 1470 2558 (by decide +kernel)) (Block.ok.part holds10_6 0 72 (by decide +kernel)))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_4 2751 1276) (Block.part data10_5 0 1470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2751 1276 (by decide +kernel)) (Block.ok.part holds10_5 0 1470 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.part data10_4 323 2428)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 323 2428 (by decide +kernel))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_3 1846 2181) (Block.part data10_4 0 323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 1846 2181 (by decide +kernel)) (Block.ok.part holds10_4 0 323 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_2 3313 714) (Block.part data10_3 0 1846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3313 714 (by decide +kernel)) (Block.ok.part holds10_3 0 1846 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_2 1015 2298)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 1015 2298 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_1 2745 1282) (Block.part data10_2 0 1015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2745 1282 (by decide +kernel)) (Block.ok.part holds10_2 0 1015 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.part data10_1 427 2318)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 427 2318 (by decide +kernel))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 2231 1796) (Block.part data10_1 0 427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2231 1796 (by decide +kernel)) (Block.ok.part holds10_1 0 427 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2231)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2231 (by decide +kernel))

theorem holds8_37 : Block.ok 16 data8_37 :=
  Block.pass (b := (Block.part data9_25 1471 2501)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_25 1471 2501 (by decide +kernel))

theorem holds8_36 : Block.ok 16 data8_36 :=
  Block.pass (b := (Block.add (Block.part data9_24 2638 1334) (Block.part data9_25 0 1471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_24 2638 1334 (by decide +kernel)) (Block.ok.part holds9_25 0 1471 (by decide +kernel)))

theorem holds8_35 : Block.ok 16 data8_35 :=
  Block.pass (b := (Block.add (Block.part data9_23 3832 140) (Block.part data9_24 0 2638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_23 3832 140 (by decide +kernel)) (Block.ok.part holds9_24 0 2638 (by decide +kernel)))

theorem holds8_34 : Block.ok 16 data8_34 :=
  Block.pass (b := (Block.part data9_23 982 2850)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_23 982 2850 (by decide +kernel))

theorem holds8_33 : Block.ok 16 data8_33 :=
  Block.pass (b := (Block.add (Block.part data9_22 2101 1871) (Block.part data9_23 0 982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_22 2101 1871 (by decide +kernel)) (Block.ok.part holds9_23 0 982 (by decide +kernel)))

theorem holds8_32 : Block.ok 16 data8_32 :=
  Block.pass (b := (Block.add (Block.part data9_21 3113 859) (Block.part data9_22 0 2101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_21 3113 859 (by decide +kernel)) (Block.ok.part holds9_22 0 2101 (by decide +kernel)))
