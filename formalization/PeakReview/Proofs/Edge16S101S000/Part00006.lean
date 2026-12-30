module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S101S000.Data

/-! Terminal root 16. The kernel checks every transition on 160,711 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S000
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

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_0 1851 1109)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 1851 1109 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.part data12_0 895 956)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 895 956 (by decide +kernel))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 895)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 895 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_2 942 1922)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 942 1922 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 2176 688) (Block.part data11_2 0 942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2176 688 (by decide +kernel)) (Block.ok.part holds11_2 0 942 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 386 1790)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 386 1790 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 1462 1401) (Block.part data11_1 0 386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 1462 1401 (by decide +kernel)) (Block.ok.part holds11_1 0 386 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1462)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1462 (by decide +kernel))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.part data10_4 1447 2242)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 1447 2242 (by decide +kernel))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_3 2751 938) (Block.part data10_4 0 1447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 2751 938 (by decide +kernel)) (Block.ok.part holds10_4 0 1447 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.part data10_3 288 2463)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 288 2463 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_2 1598 2091) (Block.part data10_3 0 288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 1598 2091 (by decide +kernel)) (Block.ok.part holds10_3 0 288 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_1 2747 942) (Block.part data10_2 0 1598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2747 942 (by decide +kernel)) (Block.ok.part holds10_2 0 1598 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.part data10_1 365 2382)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 365 2382 (by decide +kernel))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 1997 1691) (Block.part data10_1 0 365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 1997 1691 (by decide +kernel)) (Block.ok.part holds10_1 0 365 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1997)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1997 (by decide +kernel))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.part data9_7 1255 2633)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_7 1255 2633 (by decide +kernel))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_6 2738 1149) (Block.part data9_7 0 1255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 2738 1149 (by decide +kernel)) (Block.ok.part holds9_7 0 1255 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.part data9_6 182 2556)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 182 2556 (by decide +kernel))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_5 1312 2575) (Block.part data9_6 0 182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 1312 2575 (by decide +kernel)) (Block.ok.part holds9_6 0 182 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_4 2285 1602) (Block.part data9_5 0 1312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2285 1602 (by decide +kernel)) (Block.ok.part holds9_5 0 1312 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 3271 617) (Block.part data9_4 0 2285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 3271 617 (by decide +kernel)) (Block.ok.part holds9_4 0 2285 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_3 194 3077)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 194 3077 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_2 913 2974) (Block.part data9_3 0 194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 913 2974 (by decide +kernel)) (Block.ok.part holds9_3 0 194 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 1745 2142) (Block.part data9_2 0 913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1745 2142 (by decide +kernel)) (Block.ok.part holds9_2 0 913 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2831 1056) (Block.part data9_1 0 1745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2831 1056 (by decide +kernel)) (Block.ok.part holds9_1 0 1745 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2831)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2831 (by decide +kernel))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.part data8_10 725 2983)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_10 725 2983 (by decide +kernel))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_9 1518 2189) (Block.part data8_10 0 725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 1518 2189 (by decide +kernel)) (Block.ok.part holds8_10 0 725 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_8 2352 1355) (Block.part data8_9 0 1518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 2352 1355 (by decide +kernel)) (Block.ok.part holds8_9 0 1518 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_7 3048 659) (Block.part data8_8 0 2352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 3048 659 (by decide +kernel)) (Block.ok.part holds8_8 0 2352 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_6 3500 207) (Block.part data8_7 0 3048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 3500 207 (by decide +kernel)) (Block.ok.part holds8_7 0 3048 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.part data8_6 308 3192)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_6 308 3192 (by decide +kernel))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_5 750 2958) (Block.part data8_6 0 308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 750 2958 (by decide +kernel)) (Block.ok.part holds8_6 0 308 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_4 1172 2535) (Block.part data8_5 0 750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1172 2535 (by decide +kernel)) (Block.ok.part holds8_5 0 750 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 1523 2184) (Block.part data8_4 0 1172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 1523 2184 (by decide +kernel)) (Block.ok.part holds8_4 0 1172 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 1872 1835) (Block.part data8_3 0 1523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 1872 1835 (by decide +kernel)) (Block.ok.part holds8_3 0 1523 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 2262 1445) (Block.part data8_2 0 1872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2262 1445 (by decide +kernel)) (Block.ok.part holds8_2 0 1872 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2888 819) (Block.part data8_1 0 2262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2888 819 (by decide +kernel)) (Block.ok.part holds8_1 0 2262 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2888)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2888 (by decide +kernel))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.part data7_12 1025 2858)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_12 1025 2858 (by decide +kernel))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_11 1998 1884) (Block.part data7_12 0 1025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 1998 1884 (by decide +kernel)) (Block.ok.part holds7_12 0 1025 (by decide +kernel)))
