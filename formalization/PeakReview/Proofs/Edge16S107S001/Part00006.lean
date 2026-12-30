module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S107S001.Data

/-! Terminal root 16. The kernel checks every transition on 164,347 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S001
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
  Block.pass (b := (Block.part data11_0 1024 888)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1024 888 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1024)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1024 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_1 1997 1528)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1997 1528 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 816 1181)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 816 1181 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 3024 500) (Block.part data10_1 0 816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3024 500 (by decide +kernel)) (Block.ok.part holds10_1 0 816 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1609 1415)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1609 1415 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1609)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1609 (by decide +kernel))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.part data9_4 1661 1698)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 1661 1698 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_3 3150 209) (Block.part data9_4 0 1661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 3150 209 (by decide +kernel)) (Block.ok.part holds9_4 0 1661 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_3 843 2307)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 843 2307 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 1863 1496) (Block.part data9_3 0 843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1863 1496 (by decide +kernel)) (Block.ok.part holds9_3 0 843 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 2893 466) (Block.part data9_2 0 1863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2893 466 (by decide +kernel)) (Block.ok.part holds9_2 0 1863 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_1 719 2174)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 719 2174 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2022 1336) (Block.part data9_1 0 719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2022 1336 (by decide +kernel)) (Block.ok.part holds9_1 0 719 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2022)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2022 (by decide +kernel))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.part data8_7 1429 2261)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_7 1429 2261 (by decide +kernel))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_6 2647 1043) (Block.part data8_7 0 1429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2647 1043 (by decide +kernel)) (Block.ok.part holds8_7 0 1429 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.part data8_6 14 2633)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_6 14 2633 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_5 729 2961) (Block.part data8_6 0 14))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 729 2961 (by decide +kernel)) (Block.ok.part holds8_6 0 14 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_4 1292 2398) (Block.part data8_5 0 729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1292 2398 (by decide +kernel)) (Block.ok.part holds8_5 0 729 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_3 1887 1803) (Block.part data8_4 0 1292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 1887 1803 (by decide +kernel)) (Block.ok.part holds8_4 0 1292 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_2 2603 1087) (Block.part data8_3 0 1887))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2603 1087 (by decide +kernel)) (Block.ok.part holds8_3 0 1887 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_2 86 2517)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 86 2517 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 1231 2459) (Block.part data8_2 0 86))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1231 2459 (by decide +kernel)) (Block.ok.part holds8_2 0 86 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2420 1269) (Block.part data8_1 0 1231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2420 1269 (by decide +kernel)) (Block.ok.part holds8_1 0 1231 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2420)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2420 (by decide +kernel))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.part data7_10 982 3029)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_10 982 3029 (by decide +kernel))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_9 1876 2135) (Block.part data7_10 0 982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 1876 2135 (by decide +kernel)) (Block.ok.part holds7_10 0 982 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_8 2687 1324) (Block.part data7_9 0 1876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2687 1324 (by decide +kernel)) (Block.ok.part holds7_9 0 1876 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_7 3779 232) (Block.part data7_8 0 2687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3779 232 (by decide +kernel)) (Block.ok.part holds7_8 0 2687 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.part data7_7 648 3131)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_7 648 3131 (by decide +kernel))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_6 1382 2629) (Block.part data7_7 0 648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 1382 2629 (by decide +kernel)) (Block.ok.part holds7_7 0 648 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_5 2053 1958) (Block.part data7_6 0 1382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2053 1958 (by decide +kernel)) (Block.ok.part holds7_6 0 1382 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_4 2904 1107) (Block.part data7_5 0 2053))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2904 1107 (by decide +kernel)) (Block.ok.part holds7_5 0 2053 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_3 3698 313) (Block.part data7_4 0 2904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3698 313 (by decide +kernel)) (Block.ok.part holds7_4 0 2904 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_3 586 3112)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 586 3112 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 1496 2515) (Block.part data7_3 0 586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1496 2515 (by decide +kernel)) (Block.ok.part holds7_3 0 586 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 2387 1624) (Block.part data7_2 0 1496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2387 1624 (by decide +kernel)) (Block.ok.part holds7_2 0 1496 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3134 876) (Block.part data7_1 0 2387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3134 876 (by decide +kernel)) (Block.ok.part holds7_1 0 2387 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3134)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3134 (by decide +kernel))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.part data6_13 950 3027)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_13 950 3027 (by decide +kernel))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_12 1906 2071) (Block.part data6_13 0 950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 1906 2071 (by decide +kernel)) (Block.ok.part holds6_13 0 950 (by decide +kernel)))
