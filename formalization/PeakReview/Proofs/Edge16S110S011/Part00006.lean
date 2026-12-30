module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S110S011.Data

/-! Terminal root 16. The kernel checks every transition on 164,025 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S011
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

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.part data15_0 1009 1236)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 1009 1236 (by decide +kernel))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.part data15_0 0 1009)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 0 1009 (by decide +kernel))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.part data14_1 1116 2323)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_1 1116 2323 (by decide +kernel))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_0 2121 1317) (Block.part data14_1 0 1116))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_0 2121 1317 (by decide +kernel)) (Block.ok.part holds14_1 0 1116 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 2121)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 2121 (by decide +kernel))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.part data13_2 1852 1706)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_2 1852 1706 (by decide +kernel))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_1 3531 26) (Block.part data13_2 0 1852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 3531 26 (by decide +kernel)) (Block.ok.part holds13_2 0 1852 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.part data13_1 1784 1747)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_1 1784 1747 (by decide +kernel))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_0 3391 166) (Block.part data13_1 0 1784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 3391 166 (by decide +kernel)) (Block.ok.part holds13_1 0 1784 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.part data13_0 1506 1885)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 1506 1885 (by decide +kernel))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 1506)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 1506 (by decide +kernel))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.part data12_5 1226 2265)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_5 1226 2265 (by decide +kernel))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_4 2362 1129) (Block.part data12_5 0 1226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 2362 1129 (by decide +kernel)) (Block.ok.part holds12_5 0 1226 (by decide +kernel)))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.part data12_4 106 2256)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_4 106 2256 (by decide +kernel))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_3 1199 2292) (Block.part data12_4 0 106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 1199 2292 (by decide +kernel)) (Block.ok.part holds12_4 0 106 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_2 2588 903) (Block.part data12_3 0 1199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 2588 903 (by decide +kernel)) (Block.ok.part holds12_3 0 1199 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.part data12_2 463 2125)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_2 463 2125 (by decide +kernel))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_1 1773 1718) (Block.part data12_2 0 463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 1773 1718 (by decide +kernel)) (Block.ok.part holds12_2 0 463 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_0 3433 58) (Block.part data12_1 0 1773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 3433 58 (by decide +kernel)) (Block.ok.part holds12_1 0 1773 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.part data12_0 1855 1578)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 1855 1578 (by decide +kernel))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1855)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1855 (by decide +kernel))

theorem holds10_17 : Block.ok 16 data10_17 :=
  Block.pass (b := (Block.part data11_9 1752 2216)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_9 1752 2216 (by decide +kernel))

theorem holds10_16 : Block.ok 16 data10_16 :=
  Block.pass (b := (Block.add (Block.part data11_8 3236 731) (Block.part data11_9 0 1752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 3236 731 (by decide +kernel)) (Block.ok.part holds11_9 0 1752 (by decide +kernel)))

theorem holds10_15 : Block.ok 16 data10_15 :=
  Block.pass (b := (Block.part data11_8 716 2520)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_8 716 2520 (by decide +kernel))

theorem holds10_14 : Block.ok 16 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_7 1909 2058) (Block.part data11_8 0 716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 1909 2058 (by decide +kernel)) (Block.ok.part holds11_8 0 716 (by decide +kernel)))

theorem holds10_13 : Block.ok 16 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_6 3275 693) (Block.part data11_7 0 1909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 3275 693 (by decide +kernel)) (Block.ok.part holds11_7 0 1909 (by decide +kernel)))

theorem holds10_12 : Block.ok 16 data10_12 :=
  Block.pass (b := (Block.part data11_6 467 2808)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_6 467 2808 (by decide +kernel))

theorem holds10_11 : Block.ok 16 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_5 2056 1911) (Block.part data11_6 0 467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 2056 1911 (by decide +kernel)) (Block.ok.part holds11_6 0 467 (by decide +kernel)))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_4 3514 453) (Block.part data11_5 0 2056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 3514 453 (by decide +kernel)) (Block.ok.part holds11_5 0 2056 (by decide +kernel)))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.part data11_4 1347 2167)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 1347 2167 (by decide +kernel))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_3 3078 890) (Block.part data11_4 0 1347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3078 890 (by decide +kernel)) (Block.ok.part holds11_4 0 1347 (by decide +kernel)))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.part data11_3 865 2213)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 865 2213 (by decide +kernel))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_2 2794 1173) (Block.part data11_3 0 865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 2794 1173 (by decide +kernel)) (Block.ok.part holds11_3 0 865 (by decide +kernel)))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.part data11_2 651 2143)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 651 2143 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_1 2666 1301) (Block.part data11_2 0 651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2666 1301 (by decide +kernel)) (Block.ok.part holds11_2 0 651 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.part data11_1 1125 1541)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 1125 1541 (by decide +kernel))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_0 3481 486) (Block.part data11_1 0 1125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3481 486 (by decide +kernel)) (Block.ok.part holds11_1 0 1125 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1804 1677)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1804 1677 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1804)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1804 (by decide +kernel))

theorem holds9_30 : Block.ok 16 data9_30 :=
  Block.pass (b := (Block.part data10_17 1811 2147)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_17 1811 2147 (by decide +kernel))

theorem holds9_29 : Block.ok 16 data9_29 :=
  Block.pass (b := (Block.add (Block.part data10_16 3553 405) (Block.part data10_17 0 1811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_16 3553 405 (by decide +kernel)) (Block.ok.part holds10_17 0 1811 (by decide +kernel)))

theorem holds9_28 : Block.ok 16 data9_28 :=
  Block.pass (b := (Block.part data10_16 1301 2252)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_16 1301 2252 (by decide +kernel))
