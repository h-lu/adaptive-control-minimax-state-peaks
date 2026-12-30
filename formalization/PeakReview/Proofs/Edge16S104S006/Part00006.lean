module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S104S006.Data

/-! Terminal root 16. The kernel checks every transition on 166,079 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S006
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

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.part data11_0 2474 926)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 2474 926 (by decide +kernel))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_0 1555 919)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1555 919 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 825 730)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 825 730 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 825)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 825 (by decide +kernel))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.part data10_3 2092 1149)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 2092 1149 (by decide +kernel))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.part data10_3 762 1330)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 762 1330 (by decide +kernel))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_2 2622 618) (Block.part data10_3 0 762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2622 618 (by decide +kernel)) (Block.ok.part holds10_3 0 762 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_2 1017 1605)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 1017 1605 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_1 2766 474) (Block.part data10_2 0 1017))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2766 474 (by decide +kernel)) (Block.ok.part holds10_2 0 1017 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_1 1456 1310)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1456 1310 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 89 1367)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 89 1367 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 2194 1046) (Block.part data10_1 0 89))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2194 1046 (by decide +kernel)) (Block.ok.part holds10_1 0 89 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1241 953)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1241 953 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1241)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1241 (by decide +kernel))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.part data9_9 1653 2067)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_9 1653 2067 (by decide +kernel))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_8 3355 365) (Block.part data9_9 0 1653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 3355 365 (by decide +kernel)) (Block.ok.part holds9_9 0 1653 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.part data9_8 1362 1993)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 1362 1993 (by decide +kernel))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_7 2978 742) (Block.part data9_8 0 1362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 2978 742 (by decide +kernel)) (Block.ok.part holds9_8 0 1362 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.part data9_7 635 2343)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_7 635 2343 (by decide +kernel))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_6 1997 1723) (Block.part data9_7 0 635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 1997 1723 (by decide +kernel)) (Block.ok.part holds9_7 0 635 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_5 3212 508) (Block.part data9_6 0 1997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 3212 508 (by decide +kernel)) (Block.ok.part holds9_6 0 1997 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.part data9_5 843 2369)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_5 843 2369 (by decide +kernel))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_4 2321 1399) (Block.part data9_5 0 843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2321 1399 (by decide +kernel)) (Block.ok.part holds9_5 0 843 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.part data9_4 58 2263)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 58 2263 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_3 1526 2194) (Block.part data9_4 0 58))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1526 2194 (by decide +kernel)) (Block.ok.part holds9_4 0 58 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_2 2819 901) (Block.part data9_3 0 1526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2819 901 (by decide +kernel)) (Block.ok.part holds9_3 0 1526 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_2 696 2123)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 696 2123 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 2224 1496) (Block.part data9_2 0 696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2224 1496 (by decide +kernel)) (Block.ok.part holds9_2 0 696 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_1 214 2010)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 214 2010 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 1896 1823) (Block.part data9_1 0 214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 1896 1823 (by decide +kernel)) (Block.ok.part holds9_1 0 214 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1896)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1896 (by decide +kernel))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.part data8_16 1055 2916)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_16 1055 2916 (by decide +kernel))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_15 2310 1661) (Block.part data8_16 0 1055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 2310 1661 (by decide +kernel)) (Block.ok.part holds8_16 0 1055 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_14 3691 280) (Block.part data8_15 0 2310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 3691 280 (by decide +kernel)) (Block.ok.part holds8_15 0 2310 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.part data8_14 1123 2568)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_14 1123 2568 (by decide +kernel))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_13 2514 1457) (Block.part data8_14 0 1123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 2514 1457 (by decide +kernel)) (Block.ok.part holds8_14 0 1123 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_12 3669 302) (Block.part data8_13 0 2514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 3669 302 (by decide +kernel)) (Block.ok.part holds8_13 0 2514 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.part data8_12 611 3058)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_12 611 3058 (by decide +kernel))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_11 1446 2525) (Block.part data8_12 0 611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 1446 2525 (by decide +kernel)) (Block.ok.part holds8_12 0 611 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_10 2309 1662) (Block.part data8_11 0 1446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 2309 1662 (by decide +kernel)) (Block.ok.part holds8_11 0 1446 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_9 2967 1004) (Block.part data8_10 0 2309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 2967 1004 (by decide +kernel)) (Block.ok.part holds8_10 0 2309 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_8 3681 290) (Block.part data8_9 0 2967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 3681 290 (by decide +kernel)) (Block.ok.part holds8_9 0 2967 (by decide +kernel)))
