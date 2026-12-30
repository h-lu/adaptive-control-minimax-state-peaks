module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S090S000.Data

/-! Terminal root 16. The kernel checks every transition on 107,577 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 402 666)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 402 666 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 402)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 402 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.part data3_1 742 1300)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 742 1300 (by decide +kernel))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_0 1483 559) (Block.part data3_1 0 742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 1483 559 (by decide +kernel)) (Block.ok.part holds3_1 0 742 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 654 829)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 654 829 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 654)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 654 (by decide +kernel))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.part data2_3 1915 2035)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 1915 2035 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_2 3840 110) (Block.part data2_3 0 1915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 3840 110 (by decide +kernel)) (Block.ok.part holds2_3 0 1915 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_2 1897 1943)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 1897 1943 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_2 163 1734)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 163 1734 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_1 2470 1480) (Block.part data2_2 0 163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2470 1480 (by decide +kernel)) (Block.ok.part holds2_2 0 163 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_1 872 1598)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 872 1598 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_0 3106 844) (Block.part data2_1 0 872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3106 844 (by decide +kernel)) (Block.ok.part holds2_1 0 872 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 1566 1540)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1566 1540 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1566)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1566 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_8 944 2940)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_8 944 2940 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_7 1801 2083) (Block.part data1_8 0 944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1801 2083 (by decide +kernel)) (Block.ok.part holds1_8 0 944 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_6 3043 840) (Block.part data1_7 0 1801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 3043 840 (by decide +kernel)) (Block.ok.part holds1_7 0 1801 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.part data1_6 493 2550)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_6 493 2550 (by decide +kernel))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_5 1903 1981) (Block.part data1_6 0 493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1903 1981 (by decide +kernel)) (Block.ok.part holds1_6 0 493 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_4 3454 429) (Block.part data1_5 0 1903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3454 429 (by decide +kernel)) (Block.ok.part holds1_5 0 1903 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.part data1_4 902 2552)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_4 902 2552 (by decide +kernel))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_3 2181 1703) (Block.part data1_4 0 902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2181 1703 (by decide +kernel)) (Block.ok.part holds1_4 0 902 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_2 3475 408) (Block.part data1_3 0 2181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3475 408 (by decide +kernel)) (Block.ok.part holds1_3 0 2181 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.part data1_2 648 2827)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 648 2827 (by decide +kernel))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 1742 2142) (Block.part data1_2 0 648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 1742 2142 (by decide +kernel)) (Block.ok.part holds1_2 0 648 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2860 1023) (Block.part data1_1 0 1742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2860 1023 (by decide +kernel)) (Block.ok.part holds1_1 0 1742 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2860)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2860 (by decide +kernel))
