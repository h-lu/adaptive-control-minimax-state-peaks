module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S107S007.Data

/-! Terminal root 16. The kernel checks every transition on 163,998 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S007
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

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.part data13_0 2057 1858)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 2057 1858 (by decide +kernel))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 2057)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 2057 (by decide +kernel))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.part data12_1 2155 1346)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 2155 1346 (by decide +kernel))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_1 42 2113)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 42 2113 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 1761 1740) (Block.part data12_1 0 42))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 1761 1740 (by decide +kernel)) (Block.ok.part holds12_1 0 42 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1761)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1761 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.part data11_3 1423 1876)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 1423 1876 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_2 2442 857) (Block.part data11_3 0 1423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 2442 857 (by decide +kernel)) (Block.ok.part holds11_3 0 1423 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 3249 50) (Block.part data11_2 0 2442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3249 50 (by decide +kernel)) (Block.ok.part holds11_2 0 2442 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 986 2263)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 986 2263 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 2367 932) (Block.part data11_1 0 986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2367 932 (by decide +kernel)) (Block.ok.part holds11_1 0 986 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 2367)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 2367 (by decide +kernel))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.part data10_5 2093 1914)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 2093 1914 (by decide +kernel))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.part data10_5 111 1982)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 111 1982 (by decide +kernel))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_4 2249 1757) (Block.part data10_5 0 111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2249 1757 (by decide +kernel)) (Block.ok.part holds10_5 0 111 (by decide +kernel)))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.part data10_4 362 1887)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 362 1887 (by decide +kernel))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_3 2237 1769) (Block.part data10_4 0 362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 2237 1769 (by decide +kernel)) (Block.ok.part holds10_4 0 362 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_3 142 2095)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 142 2095 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_2 1986 2021) (Block.part data10_3 0 142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 1986 2021 (by decide +kernel)) (Block.ok.part holds10_3 0 142 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_1 3881 125) (Block.part data10_2 0 1986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3881 125 (by decide +kernel)) (Block.ok.part holds10_2 0 1986 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 1882 1999)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1882 1999 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 4001 5) (Block.part data10_1 0 1882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 4001 5 (by decide +kernel)) (Block.ok.part holds10_1 0 1882 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1921 2080)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1921 2080 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1921)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1921 (by decide +kernel))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.part data9_11 1938 1967)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_11 1938 1967 (by decide +kernel))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.part data9_11 120 1818)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_11 120 1818 (by decide +kernel))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_10 2271 1634) (Block.part data9_11 0 120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 2271 1634 (by decide +kernel)) (Block.ok.part holds9_11 0 120 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.part data9_10 510 1761)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_10 510 1761 (by decide +kernel))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.add (Block.part data9_9 2507 1397) (Block.part data9_10 0 510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 2507 1397 (by decide +kernel)) (Block.ok.part holds9_10 0 510 (by decide +kernel)))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.part data9_9 461 2046)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_9 461 2046 (by decide +kernel))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_8 2325 1580) (Block.part data9_9 0 461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 2325 1580 (by decide +kernel)) (Block.ok.part holds9_9 0 461 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.part data9_8 202 2123)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 202 2123 (by decide +kernel))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_7 1840 2064) (Block.part data9_8 0 202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 1840 2064 (by decide +kernel)) (Block.ok.part holds9_8 0 202 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_6 3569 336) (Block.part data9_7 0 1840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 3569 336 (by decide +kernel)) (Block.ok.part holds9_7 0 1840 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.part data9_6 1393 2176)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 1393 2176 (by decide +kernel))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_5 3138 767) (Block.part data9_6 0 1393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 3138 767 (by decide +kernel)) (Block.ok.part holds9_6 0 1393 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.part data9_5 1062 2076)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_5 1062 2076 (by decide +kernel))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_4 2847 1057) (Block.part data9_5 0 1062))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2847 1057 (by decide +kernel)) (Block.ok.part holds9_5 0 1062 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.part data9_4 565 2282)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 565 2282 (by decide +kernel))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_3 2227 1678) (Block.part data9_4 0 565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2227 1678 (by decide +kernel)) (Block.ok.part holds9_4 0 565 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.part data9_3 90 2137)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 90 2137 (by decide +kernel))
