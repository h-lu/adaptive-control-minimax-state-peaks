module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S111S001.Data

/-! Terminal root 16. The kernel checks every transition on 86,082 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S111S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 1053 680)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1053 680 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1053)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1053 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_1 2978 732)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 2978 732 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_1 1878 1100)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 1878 1100 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_1 892 986)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 892 986 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_0 3327 382) (Block.part data2_1 0 892))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3327 382 (by decide +kernel)) (Block.ok.part holds2_1 0 892 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.part data2_0 2296 1031)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 2296 1031 (by decide +kernel))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 1250 1046)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1250 1046 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1250)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1250 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_6 2010 1600)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_6 2010 1600 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.part data1_6 487 1523)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_6 487 1523 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_5 2660 950) (Block.part data1_6 0 487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 2660 950 (by decide +kernel)) (Block.ok.part holds1_6 0 487 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.part data1_5 1040 1620)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 1040 1620 (by decide +kernel))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_4 2755 855) (Block.part data1_5 0 1040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2755 855 (by decide +kernel)) (Block.ok.part holds1_5 0 1040 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.part data1_4 756 1999)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_4 756 1999 (by decide +kernel))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_3 2171 1439) (Block.part data1_4 0 756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2171 1439 (by decide +kernel)) (Block.ok.part holds1_4 0 756 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_2 3400 210) (Block.part data1_3 0 2171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3400 210 (by decide +kernel)) (Block.ok.part holds1_3 0 2171 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.part data1_2 1094 2306)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 1094 2306 (by decide +kernel))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_1 2669 941) (Block.part data1_2 0 1094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2669 941 (by decide +kernel)) (Block.ok.part holds1_2 0 1094 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.part data1_1 655 2014)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 655 2014 (by decide +kernel))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2185 1424) (Block.part data1_1 0 655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2185 1424 (by decide +kernel)) (Block.ok.part holds1_1 0 655 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2185)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2185 (by decide +kernel))
