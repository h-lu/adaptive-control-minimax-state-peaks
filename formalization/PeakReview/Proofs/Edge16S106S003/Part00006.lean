module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S106S003.Data

/-! Terminal root 16. The kernel checks every transition on 157,962 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_0 2663 1086)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 2663 1086 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 1423 1240)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1423 1240 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1423)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1423 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_2 1547 1502)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 1547 1502 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_1 2883 166) (Block.part data5_2 0 1547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2883 166 (by decide +kernel)) (Block.ok.part holds5_2 0 1547 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_1 1131 1752)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1131 1752 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2001 1048) (Block.part data5_1 0 1131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2001 1048 (by decide +kernel)) (Block.ok.part holds5_1 0 1131 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2001)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2001 (by decide +kernel))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.part data4_4 1775 1973)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_4 1775 1973 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_3 3528 220) (Block.part data4_4 0 1775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3528 220 (by decide +kernel)) (Block.ok.part holds4_4 0 1775 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.part data4_3 1511 2017)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 1511 2017 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_2 3124 624) (Block.part data4_3 0 1511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3124 624 (by decide +kernel)) (Block.ok.part holds4_3 0 1511 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_2 1063 2061)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 1063 2061 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_1 2811 937) (Block.part data4_2 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2811 937 (by decide +kernel)) (Block.ok.part holds4_2 0 1063 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_1 617 2194)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 617 2194 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2128 1619) (Block.part data4_1 0 617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2128 1619 (by decide +kernel)) (Block.ok.part holds4_1 0 617 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2128)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2128 (by decide +kernel))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.part data3_8 998 2762)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_8 998 2762 (by decide +kernel))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_7 2028 1731) (Block.part data3_8 0 998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 2028 1731 (by decide +kernel)) (Block.ok.part holds3_8 0 998 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_6 3040 720) (Block.part data3_7 0 2028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 3040 720 (by decide +kernel)) (Block.ok.part holds3_7 0 2028 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.part data3_6 496 2544)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_6 496 2544 (by decide +kernel))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_5 1668 2091) (Block.part data3_6 0 496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1668 2091 (by decide +kernel)) (Block.ok.part holds3_6 0 496 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_4 2889 871) (Block.part data3_5 0 1668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2889 871 (by decide +kernel)) (Block.ok.part holds3_5 0 1668 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_4 334 2555)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 334 2555 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_3 1552 2207) (Block.part data3_4 0 334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1552 2207 (by decide +kernel)) (Block.ok.part holds3_4 0 334 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_2 2766 994) (Block.part data3_3 0 1552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2766 994 (by decide +kernel)) (Block.ok.part holds3_3 0 1552 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.part data3_2 148 2618)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 148 2618 (by decide +kernel))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 1257 2502) (Block.part data3_2 0 148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1257 2502 (by decide +kernel)) (Block.ok.part holds3_2 0 148 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2340 1419) (Block.part data3_1 0 1257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2340 1419 (by decide +kernel)) (Block.ok.part holds3_1 0 1257 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2340)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2340 (by decide +kernel))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.part data2_12 125 3609)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_12 125 3609 (by decide +kernel))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_11 268 3465) (Block.part data2_12 0 125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 268 3465 (by decide +kernel)) (Block.ok.part holds2_12 0 125 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_10 457 3276) (Block.part data2_11 0 268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 457 3276 (by decide +kernel)) (Block.ok.part holds2_11 0 268 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 765 2969) (Block.part data2_10 0 457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 765 2969 (by decide +kernel)) (Block.ok.part holds2_10 0 457 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 1027 2706) (Block.part data2_9 0 765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 1027 2706 (by decide +kernel)) (Block.ok.part holds2_9 0 765 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 1317 2416) (Block.part data2_8 0 1027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1317 2416 (by decide +kernel)) (Block.ok.part holds2_8 0 1027 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 1590 2144) (Block.part data2_7 0 1317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1590 2144 (by decide +kernel)) (Block.ok.part holds2_7 0 1317 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 1875 1858) (Block.part data2_6 0 1590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1875 1858 (by decide +kernel)) (Block.ok.part holds2_6 0 1590 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 2076 1657) (Block.part data2_5 0 1875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2076 1657 (by decide +kernel)) (Block.ok.part holds2_5 0 1875 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 2368 1366) (Block.part data2_4 0 2076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2368 1366 (by decide +kernel)) (Block.ok.part holds2_4 0 2076 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 2610 1123) (Block.part data2_3 0 2368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2610 1123 (by decide +kernel)) (Block.ok.part holds2_3 0 2368 (by decide +kernel)))
