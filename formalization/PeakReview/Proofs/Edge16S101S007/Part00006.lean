module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S101S007.Data

/-! Terminal root 16. The kernel checks every transition on 165,016 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := data17_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds17_0

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := data16_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.part data15_0 2387 1407)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 2387 1407 (by decide +kernel))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.part data15_0 1158 1229)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 1158 1229 (by decide +kernel))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.part data15_0 0 1158)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 0 1158 (by decide +kernel))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.part data14_2 34 2672)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_2 34 2672 (by decide +kernel))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_1 1027 1679) (Block.part data14_2 0 34))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1027 1679 (by decide +kernel)) (Block.ok.part holds14_2 0 34 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_0 1935 770) (Block.part data14_1 0 1027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_0 1935 770 (by decide +kernel)) (Block.ok.part holds14_1 0 1027 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 1935)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 1935 (by decide +kernel))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.part data13_3 1449 2126)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_3 1449 2126 (by decide +kernel))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_2 2941 633) (Block.part data13_3 0 1449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 2941 633 (by decide +kernel)) (Block.ok.part holds13_3 0 1449 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.part data13_2 1510 1431)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_2 1510 1431 (by decide +kernel))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_1 3528 47) (Block.part data13_2 0 1510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 3528 47 (by decide +kernel)) (Block.ok.part holds13_2 0 1510 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.part data13_1 1802 1726)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_1 1802 1726 (by decide +kernel))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.part data13_1 251 1551)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_1 251 1551 (by decide +kernel))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_0 2124 1450) (Block.part data13_1 0 251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 2124 1450 (by decide +kernel)) (Block.ok.part holds13_1 0 251 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 2124)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 2124 (by decide +kernel))

theorem holds11_13 : Block.ok 16 data11_13 :=
  Block.pass (b := (Block.part data12_7 991 2820)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_7 991 2820 (by decide +kernel))

theorem holds11_12 : Block.ok 16 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_6 2191 1619) (Block.part data12_7 0 991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 2191 1619 (by decide +kernel)) (Block.ok.part holds12_7 0 991 (by decide +kernel)))

theorem holds11_11 : Block.ok 16 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_5 3782 28) (Block.part data12_6 0 2191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 3782 28 (by decide +kernel)) (Block.ok.part holds12_6 0 2191 (by decide +kernel)))

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.part data12_5 2004 1778)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_5 2004 1778 (by decide +kernel))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.part data12_5 87 1917)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_5 87 1917 (by decide +kernel))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_4 1537 2273) (Block.part data12_5 0 87))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 1537 2273 (by decide +kernel)) (Block.ok.part holds12_5 0 87 (by decide +kernel)))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_3 2971 840) (Block.part data12_4 0 1537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2971 840 (by decide +kernel)) (Block.ok.part holds12_4 0 1537 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.part data12_3 596 2375)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_3 596 2375 (by decide +kernel))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_2 2118 1692) (Block.part data12_3 0 596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 2118 1692 (by decide +kernel)) (Block.ok.part holds12_3 0 596 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.part data12_2 130 1988)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_2 130 1988 (by decide +kernel))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_1 1992 1818) (Block.part data12_2 0 130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 1992 1818 (by decide +kernel)) (Block.ok.part holds12_2 0 130 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_1 321 1671)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 321 1671 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 2055 1755) (Block.part data12_1 0 321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 2055 1755 (by decide +kernel)) (Block.ok.part holds12_1 0 321 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 2055)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 2055 (by decide +kernel))

theorem holds10_20 : Block.ok 16 data10_20 :=
  Block.pass (b := (Block.part data11_13 933 2949)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_13 933 2949 (by decide +kernel))

theorem holds10_19 : Block.ok 16 data10_19 :=
  Block.pass (b := (Block.add (Block.part data11_12 2062 1819) (Block.part data11_13 0 933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 2062 1819 (by decide +kernel)) (Block.ok.part holds11_13 0 933 (by decide +kernel)))

theorem holds10_18 : Block.ok 16 data10_18 :=
  Block.pass (b := (Block.add (Block.part data11_11 3281 601) (Block.part data11_12 0 2062))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 3281 601 (by decide +kernel)) (Block.ok.part holds11_12 0 2062 (by decide +kernel)))

theorem holds10_17 : Block.ok 16 data10_17 :=
  Block.pass (b := (Block.part data11_11 825 2456)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_11 825 2456 (by decide +kernel))

theorem holds10_16 : Block.ok 16 data10_16 :=
  Block.pass (b := (Block.add (Block.part data11_10 2147 1734) (Block.part data11_11 0 825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 2147 1734 (by decide +kernel)) (Block.ok.part holds11_11 0 825 (by decide +kernel)))

theorem holds10_15 : Block.ok 16 data10_15 :=
  Block.pass (b := (Block.add (Block.part data11_9 3876 6) (Block.part data11_10 0 2147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 3876 6 (by decide +kernel)) (Block.ok.part holds11_10 0 2147 (by decide +kernel)))

theorem holds10_14 : Block.ok 16 data10_14 :=
  Block.pass (b := (Block.part data11_9 1660 2216)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_9 1660 2216 (by decide +kernel))

theorem holds10_13 : Block.ok 16 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_8 2841 1040) (Block.part data11_9 0 1660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 2841 1040 (by decide +kernel)) (Block.ok.part holds11_9 0 1660 (by decide +kernel)))

theorem holds10_12 : Block.ok 16 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_7 3774 107) (Block.part data11_8 0 2841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 3774 107 (by decide +kernel)) (Block.ok.part holds11_8 0 2841 (by decide +kernel)))

theorem holds10_11 : Block.ok 16 data10_11 :=
  Block.pass (b := (Block.part data11_7 809 2965)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_7 809 2965 (by decide +kernel))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_6 1732 2150) (Block.part data11_7 0 809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 1732 2150 (by decide +kernel)) (Block.ok.part holds11_7 0 809 (by decide +kernel)))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_5 2648 1233) (Block.part data11_6 0 1732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 2648 1233 (by decide +kernel)) (Block.ok.part holds11_6 0 1732 (by decide +kernel)))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_4 3695 187) (Block.part data11_5 0 2648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 3695 187 (by decide +kernel)) (Block.ok.part holds11_5 0 2648 (by decide +kernel)))
