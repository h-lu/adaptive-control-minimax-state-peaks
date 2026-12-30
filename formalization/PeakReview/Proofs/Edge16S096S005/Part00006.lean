module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S096S005.Data

/-! Terminal root 16. The kernel checks every transition on 165,805 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096S005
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

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 756 704)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 756 704 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 756)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 756 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 805 1602)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 805 1602 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 1531 875) (Block.part data8_1 0 805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 1531 875 (by decide +kernel)) (Block.ok.part holds8_1 0 805 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1531)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1531 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_2 1661 1397)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 1661 1397 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_2 76 1585)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 76 1585 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 1448 1610) (Block.part data7_2 0 76))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1448 1610 (by decide +kernel)) (Block.ok.part holds7_2 0 76 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 2821 237) (Block.part data7_1 0 1448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2821 237 (by decide +kernel)) (Block.ok.part holds7_1 0 1448 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1314 1507)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1314 1507 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1314)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1314 (by decide +kernel))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.part data6_5 2299 1594)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 2299 1594 (by decide +kernel))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.part data6_5 501 1798)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 501 1798 (by decide +kernel))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_4 2619 1273) (Block.part data6_5 0 501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2619 1273 (by decide +kernel)) (Block.ok.part holds6_5 0 501 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.part data6_4 550 2069)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 550 2069 (by decide +kernel))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_3 2525 1367) (Block.part data6_4 0 550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2525 1367 (by decide +kernel)) (Block.ok.part holds6_4 0 550 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.part data6_3 392 2133)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 392 2133 (by decide +kernel))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_2 2080 1812) (Block.part data6_3 0 392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2080 1812 (by decide +kernel)) (Block.ok.part holds6_3 0 392 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_2 28 2052)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 28 2052 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_1 1931 1961) (Block.part data6_2 0 28))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1931 1961 (by decide +kernel)) (Block.ok.part holds6_2 0 28 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_0 3673 219) (Block.part data6_1 0 1931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 3673 219 (by decide +kernel)) (Block.ok.part holds6_1 0 1931 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 1727 1946)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1727 1946 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1727)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1727 (by decide +kernel))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.part data5_11 1832 2079)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_11 1832 2079 (by decide +kernel))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_10 3391 520) (Block.part data5_11 0 1832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 3391 520 (by decide +kernel)) (Block.ok.part holds5_11 0 1832 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.part data5_10 761 2630)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_10 761 2630 (by decide +kernel))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_9 1970 1941) (Block.part data5_10 0 761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 1970 1941 (by decide +kernel)) (Block.ok.part holds5_10 0 761 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_8 3376 535) (Block.part data5_9 0 1970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 3376 535 (by decide +kernel)) (Block.ok.part holds5_9 0 1970 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.part data5_8 810 2566)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_8 810 2566 (by decide +kernel))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_7 1979 1932) (Block.part data5_8 0 810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 1979 1932 (by decide +kernel)) (Block.ok.part holds5_8 0 810 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_6 2889 1021) (Block.part data5_7 0 1979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 2889 1021 (by decide +kernel)) (Block.ok.part holds5_7 0 1979 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.part data5_6 103 2786)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_6 103 2786 (by decide +kernel))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_5 971 2940) (Block.part data5_6 0 103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 971 2940 (by decide +kernel)) (Block.ok.part holds5_6 0 103 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_4 1842 2069) (Block.part data5_5 0 971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 1842 2069 (by decide +kernel)) (Block.ok.part holds5_5 0 971 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_3 2665 1246) (Block.part data5_4 0 1842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2665 1246 (by decide +kernel)) (Block.ok.part holds5_4 0 1842 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_2 3642 269) (Block.part data5_3 0 2665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3642 269 (by decide +kernel)) (Block.ok.part holds5_3 0 2665 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_2 708 2934)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 708 2934 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 1704 2207) (Block.part data5_2 0 708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1704 2207 (by decide +kernel)) (Block.ok.part holds5_2 0 708 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2773 1137) (Block.part data5_1 0 1704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2773 1137 (by decide +kernel)) (Block.ok.part holds5_1 0 1704 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2773)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2773 (by decide +kernel))

theorem holds3_20 : Block.ok 16 data3_20 :=
  Block.pass (b := (Block.part data4_16 680 3320)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_16 680 3320 (by decide +kernel))

theorem holds3_19 : Block.ok 16 data3_19 :=
  Block.pass (b := (Block.add (Block.part data4_15 1464 2535) (Block.part data4_16 0 680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 1464 2535 (by decide +kernel)) (Block.ok.part holds4_16 0 680 (by decide +kernel)))

theorem holds3_18 : Block.ok 16 data3_18 :=
  Block.pass (b := (Block.add (Block.part data4_14 2212 1788) (Block.part data4_15 0 1464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 2212 1788 (by decide +kernel)) (Block.ok.part holds4_15 0 1464 (by decide +kernel)))
