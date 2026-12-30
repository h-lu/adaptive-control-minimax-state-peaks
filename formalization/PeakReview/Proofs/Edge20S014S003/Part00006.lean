module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S014S003.Data

/-! Terminal root 20. The kernel checks every transition on 157,478 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := data16_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.part data10_0 2152 1682)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 2152 1682 (by decide +kernel))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.part data10_0 920 1232)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 920 1232 (by decide +kernel))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 920)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 920 (by decide +kernel))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.part data9_2 71 2878)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 71 2878 (by decide +kernel))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 507 2442) (Block.part data9_2 0 71))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 507 2442 (by decide +kernel)) (Block.ok.part holds9_2 0 71 (by decide +kernel)))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 1492 1457) (Block.part data9_1 0 507))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 1492 1457 (by decide +kernel)) (Block.ok.part holds9_1 0 507 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1492)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1492 (by decide +kernel))

theorem holds7_5 : Block.ok 20 data7_5 :=
  Block.pass (b := (Block.part data8_3 276 3140)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 276 3140 (by decide +kernel))

theorem holds7_4 : Block.ok 20 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_2 653 2763) (Block.part data8_3 0 276))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 653 2763 (by decide +kernel)) (Block.ok.part holds8_3 0 276 (by decide +kernel)))

theorem holds7_3 : Block.ok 20 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_1 1471 1945) (Block.part data8_2 0 653))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1471 1945 (by decide +kernel)) (Block.ok.part holds8_2 0 653 (by decide +kernel)))

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_0 2819 597) (Block.part data8_1 0 1471))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2819 597 (by decide +kernel)) (Block.ok.part holds8_1 0 1471 (by decide +kernel)))

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.part data8_0 1128 1691)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1128 1691 (by decide +kernel))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1128)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1128 (by decide +kernel))

theorem holds6_7 : Block.ok 20 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_4 3657 76) data7_5)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3657 76 (by decide +kernel)) holds7_5)

theorem holds6_6 : Block.ok 20 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_3 3587 146) (Block.part data7_4 0 3657))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3587 146 (by decide +kernel)) (Block.ok.part holds7_4 0 3657 (by decide +kernel)))

theorem holds6_5 : Block.ok 20 data6_5 :=
  Block.pass (b := (Block.part data7_3 373 3214)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 373 3214 (by decide +kernel))

theorem holds6_4 : Block.ok 20 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_2 1137 2596) (Block.part data7_3 0 373))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1137 2596 (by decide +kernel)) (Block.ok.part holds7_3 0 373 (by decide +kernel)))

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 2147 1586) (Block.part data7_2 0 1137))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2147 1586 (by decide +kernel)) (Block.ok.part holds7_2 0 1137 (by decide +kernel)))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 3561 172) (Block.part data7_1 0 2147))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3561 172 (by decide +kernel)) (Block.ok.part holds7_1 0 2147 (by decide +kernel)))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.part data7_0 1745 1816)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1745 1816 (by decide +kernel))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1745)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1745 (by decide +kernel))

theorem holds5_8 : Block.ok 20 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_6 3405 174) data6_7)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 3405 174 (by decide +kernel)) holds6_7)

theorem holds5_7 : Block.ok 20 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_5 3286 293) (Block.part data6_6 0 3405))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 3286 293 (by decide +kernel)) (Block.ok.part holds6_6 0 3405 (by decide +kernel)))

theorem holds5_6 : Block.ok 20 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_4 3340 239) (Block.part data6_5 0 3286))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3340 239 (by decide +kernel)) (Block.ok.part holds6_5 0 3286 (by decide +kernel)))

theorem holds5_5 : Block.ok 20 data5_5 :=
  Block.pass (b := (Block.part data6_4 8 3332)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 8 3332 (by decide +kernel))

theorem holds5_4 : Block.ok 20 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_3 593 2986) (Block.part data6_4 0 8))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 593 2986 (by decide +kernel)) (Block.ok.part holds6_4 0 8 (by decide +kernel)))

theorem holds5_3 : Block.ok 20 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_2 1139 2440) (Block.part data6_3 0 593))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1139 2440 (by decide +kernel)) (Block.ok.part holds6_3 0 593 (by decide +kernel)))

theorem holds5_2 : Block.ok 20 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 1704 1875) (Block.part data6_2 0 1139))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1704 1875 (by decide +kernel)) (Block.ok.part holds6_2 0 1139 (by decide +kernel)))

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2628 951) (Block.part data6_1 0 1704))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2628 951 (by decide +kernel)) (Block.ok.part holds6_1 0 1704 (by decide +kernel)))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2628)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2628 (by decide +kernel))

theorem holds4_9 : Block.ok 20 data4_9 :=
  Block.pass (b := (Block.part data5_8 258 3660)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_8 258 3660 (by decide +kernel))

theorem holds4_8 : Block.ok 20 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_7 475 3443) (Block.part data5_8 0 258))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 475 3443 (by decide +kernel)) (Block.ok.part holds5_8 0 258 (by decide +kernel)))

theorem holds4_7 : Block.ok 20 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_6 933 2984) (Block.part data5_7 0 475))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 933 2984 (by decide +kernel)) (Block.ok.part holds5_7 0 475 (by decide +kernel)))

theorem holds4_6 : Block.ok 20 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_5 1227 2691) (Block.part data5_6 0 933))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 1227 2691 (by decide +kernel)) (Block.ok.part holds5_6 0 933 (by decide +kernel)))

theorem holds4_5 : Block.ok 20 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_4 1549 2369) (Block.part data5_5 0 1227))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 1549 2369 (by decide +kernel)) (Block.ok.part holds5_5 0 1227 (by decide +kernel)))

theorem holds4_4 : Block.ok 20 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_3 1790 2127) (Block.part data5_4 0 1549))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1790 2127 (by decide +kernel)) (Block.ok.part holds5_4 0 1549 (by decide +kernel)))

theorem holds4_3 : Block.ok 20 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 2065 1853) (Block.part data5_3 0 1790))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2065 1853 (by decide +kernel)) (Block.ok.part holds5_3 0 1790 (by decide +kernel)))

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 2551 1367) (Block.part data5_2 0 2065))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2551 1367 (by decide +kernel)) (Block.ok.part holds5_2 0 2065 (by decide +kernel)))

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 3173 744) (Block.part data5_1 0 2551))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3173 744 (by decide +kernel)) (Block.ok.part holds5_1 0 2551 (by decide +kernel)))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 3173)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 3173 (by decide +kernel))

theorem holds3_9 : Block.ok 20 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_8 3644 93) data4_9)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 3644 93 (by decide +kernel)) holds4_9)
