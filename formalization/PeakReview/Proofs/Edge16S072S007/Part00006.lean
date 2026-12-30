module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S072S007.Data

/-! Terminal root 16. The kernel checks every transition on 165,048 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.part data14_0 1163 1657)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 1163 1657 (by decide +kernel))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 1163)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 1163 (by decide +kernel))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_0 2153 506) data13_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 2153 506 (by decide +kernel)) holds13_1)

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 2153)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 2153 (by decide +kernel))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.part data12_1 1582 2334)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 1582 2334 (by decide +kernel))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_0 3473 443) (Block.part data12_1 0 1582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 3473 443 (by decide +kernel)) (Block.ok.part holds12_1 0 1582 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.part data12_0 1642 1831)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 1642 1831 (by decide +kernel))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1642)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1642 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.part data11_3 1007 2816)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 1007 2816 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_2 1856 1967) (Block.part data11_3 0 1007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 1856 1967 (by decide +kernel)) (Block.ok.part holds11_3 0 1007 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 2829 994) (Block.part data11_2 0 1856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2829 994 (by decide +kernel)) (Block.ok.part holds11_2 0 1856 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 1005 1824)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 1005 1824 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 2265 1557) (Block.part data11_1 0 1005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2265 1557 (by decide +kernel)) (Block.ok.part holds11_1 0 1005 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 2265)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 2265 (by decide +kernel))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.part data10_5 731 2849)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 731 2849 (by decide +kernel))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_4 1017 2563) (Block.part data10_5 0 731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 1017 2563 (by decide +kernel)) (Block.ok.part holds10_5 0 731 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_3 1303 2276) (Block.part data10_4 0 1017))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 1303 2276 (by decide +kernel)) (Block.ok.part holds10_4 0 1017 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_2 2107 1473) (Block.part data10_3 0 1303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2107 1473 (by decide +kernel)) (Block.ok.part holds10_3 0 1303 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_1 3554 26) (Block.part data10_2 0 2107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3554 26 (by decide +kernel)) (Block.ok.part holds10_2 0 2107 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.part data10_1 1202 2352)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1202 2352 (by decide +kernel))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 2459 1120) (Block.part data10_1 0 1202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2459 1120 (by decide +kernel)) (Block.ok.part holds10_1 0 1202 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2459)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2459 (by decide +kernel))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.part data9_7 2375 1609)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_7 2375 1609 (by decide +kernel))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.part data9_7 336 2039)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_7 336 2039 (by decide +kernel))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_6 1906 2078) (Block.part data9_7 0 336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 1906 2078 (by decide +kernel)) (Block.ok.part holds9_7 0 336 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_5 3251 733) (Block.part data9_6 0 1906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 3251 733 (by decide +kernel)) (Block.ok.part holds9_6 0 1906 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.part data9_5 356 2895)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_5 356 2895 (by decide +kernel))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_4 1797 2187) (Block.part data9_5 0 356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 1797 2187 (by decide +kernel)) (Block.ok.part holds9_5 0 356 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_3 3061 923) (Block.part data9_4 0 1797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 3061 923 (by decide +kernel)) (Block.ok.part holds9_4 0 1797 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_3 319 2742)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 319 2742 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 1774 2210) (Block.part data9_3 0 319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1774 2210 (by decide +kernel)) (Block.ok.part holds9_3 0 319 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 3294 690) (Block.part data9_2 0 1774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 3294 690 (by decide +kernel)) (Block.ok.part holds9_2 0 1774 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_1 1184 2110)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 1184 2110 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2546 1438) (Block.part data9_1 0 1184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2546 1438 (by decide +kernel)) (Block.ok.part holds9_1 0 1184 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2546)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2546 (by decide +kernel))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.part data8_12 2139 1853)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_12 2139 1853 (by decide +kernel))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.part data8_12 304 1835)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_12 304 1835 (by decide +kernel))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_11 2585 1406) (Block.part data8_12 0 304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 2585 1406 (by decide +kernel)) (Block.ok.part holds8_12 0 304 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.part data8_11 911 1674)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_11 911 1674 (by decide +kernel))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_10 3288 703) (Block.part data8_11 0 911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 3288 703 (by decide +kernel)) (Block.ok.part holds8_11 0 911 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.part data8_10 1656 1632)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_10 1656 1632 (by decide +kernel))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_9 3952 39) (Block.part data8_10 0 1656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 3952 39 (by decide +kernel)) (Block.ok.part holds8_10 0 1656 (by decide +kernel)))
