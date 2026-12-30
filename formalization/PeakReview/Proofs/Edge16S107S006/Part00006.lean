module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S107S006.Data

/-! Terminal root 16. The kernel checks every transition on 164,711 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := data16_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_0 2350 1215)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 2350 1215 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.part data12_0 1323 1027)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 1323 1027 (by decide +kernel))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1323)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1323 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_2 1035 1823)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 1035 1823 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 2349 508) (Block.part data11_2 0 1035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2349 508 (by decide +kernel)) (Block.ok.part holds11_2 0 1035 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 742 1607)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 742 1607 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 1779 1078) (Block.part data11_1 0 742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 1779 1078 (by decide +kernel)) (Block.ok.part holds11_1 0 742 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1779)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1779 (by decide +kernel))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.part data10_4 1318 2219)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 1318 2219 (by decide +kernel))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_3 2951 585) (Block.part data10_4 0 1318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 2951 585 (by decide +kernel)) (Block.ok.part holds10_4 0 1318 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_3 885 2066)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 885 2066 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_2 2536 1001) (Block.part data10_3 0 885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2536 1001 (by decide +kernel)) (Block.ok.part holds10_3 0 885 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_2 274 2262)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 274 2262 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_1 1417 2119) (Block.part data10_2 0 274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 1417 2119 (by decide +kernel)) (Block.ok.part holds10_2 0 274 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 3061 475) (Block.part data10_1 0 1417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3061 475 (by decide +kernel)) (Block.ok.part holds10_1 0 1417 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1650 1411)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1650 1411 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1650)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1650 (by decide +kernel))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.part data9_8 2027 2000)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 2027 2000 (by decide +kernel))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.part data9_8 114 1913)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 114 1913 (by decide +kernel))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_7 2176 1851) (Block.part data9_8 0 114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 2176 1851 (by decide +kernel)) (Block.ok.part holds9_8 0 114 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.part data9_7 178 1998)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_7 178 1998 (by decide +kernel))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_6 2155 1872) (Block.part data9_7 0 178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 2155 1872 (by decide +kernel)) (Block.ok.part holds9_7 0 178 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.part data9_6 170 1985)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 170 1985 (by decide +kernel))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_5 2251 1776) (Block.part data9_6 0 170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2251 1776 (by decide +kernel)) (Block.ok.part holds9_6 0 170 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.part data9_5 264 1987)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_5 264 1987 (by decide +kernel))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_4 2318 1709) (Block.part data9_5 0 264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2318 1709 (by decide +kernel)) (Block.ok.part holds9_5 0 264 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.part data9_4 106 2212)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 106 2212 (by decide +kernel))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_3 1923 2104) (Block.part data9_4 0 106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1923 2104 (by decide +kernel)) (Block.ok.part holds9_4 0 106 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_2 3856 171) (Block.part data9_3 0 1923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 3856 171 (by decide +kernel)) (Block.ok.part holds9_3 0 1923 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.part data9_2 2030 1826)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 2030 1826 (by decide +kernel))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_2 248 1782)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 248 1782 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_1 2616 1411) (Block.part data9_2 0 248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2616 1411 (by decide +kernel)) (Block.ok.part holds9_2 0 248 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_1 1046 1570)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 1046 1570 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_0 3443 584) (Block.part data9_1 0 1046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 3443 584 (by decide +kernel)) (Block.ok.part holds9_1 0 1046 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 1821 1622)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 1821 1622 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1821)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1821 (by decide +kernel))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.part data8_18 1058 2813)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_18 1058 2813 (by decide +kernel))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_17 2221 1649) (Block.part data8_18 0 1058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 2221 1649 (by decide +kernel)) (Block.ok.part holds8_18 0 1058 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_16 3189 681) (Block.part data8_17 0 2221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 3189 681 (by decide +kernel)) (Block.ok.part holds8_17 0 2221 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.part data8_16 468 2721)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_16 468 2721 (by decide +kernel))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_15 1280 2590) (Block.part data8_16 0 468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 1280 2590 (by decide +kernel)) (Block.ok.part holds8_16 0 468 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_14 2198 1672) (Block.part data8_15 0 1280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 2198 1672 (by decide +kernel)) (Block.ok.part holds8_15 0 1280 (by decide +kernel)))
