module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S037.Data

/-! Terminal root 16. The kernel checks every transition on 163,925 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S037
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds30_0 : Block.ok 16 data30_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := data30_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds30_0

theorem holds28_3 : Block.ok 16 data28_3 :=
  Block.pass (b := (Block.part data29_0 1433 244)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 1433 244 (by decide +kernel))

theorem holds28_2 : Block.ok 16 data28_2 :=
  Block.pass (b := (Block.part data29_0 957 476)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 957 476 (by decide +kernel))

theorem holds28_1 : Block.ok 16 data28_1 :=
  Block.pass (b := (Block.part data29_0 417 540)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 417 540 (by decide +kernel))

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 417)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 417 (by decide +kernel))

theorem holds27_9 : Block.ok 16 data27_9 :=
  Block.pass (b := (Block.part data28_3 2303 1528)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_3 2303 1528 (by decide +kernel))

theorem holds27_8 : Block.ok 16 data27_8 :=
  Block.pass (b := (Block.part data28_3 496 1807)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_3 496 1807 (by decide +kernel))

theorem holds27_7 : Block.ok 16 data27_7 :=
  Block.pass (b := (Block.add (Block.part data28_2 2239 1591) (Block.part data28_3 0 496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 2239 1591 (by decide +kernel)) (Block.ok.part holds28_3 0 496 (by decide +kernel)))

theorem holds27_6 : Block.ok 16 data27_6 :=
  Block.pass (b := (Block.part data28_2 195 2044)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_2 195 2044 (by decide +kernel))

theorem holds27_5 : Block.ok 16 data27_5 :=
  Block.pass (b := (Block.add (Block.part data28_1 2099 1732) (Block.part data28_2 0 195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 2099 1732 (by decide +kernel)) (Block.ok.part holds28_2 0 195 (by decide +kernel)))

theorem holds27_4 : Block.ok 16 data27_4 :=
  Block.pass (b := (Block.part data28_1 665 1434)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_1 665 1434 (by decide +kernel))

theorem holds27_3 : Block.ok 16 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_0 3340 490) (Block.part data28_1 0 665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 3340 490 (by decide +kernel)) (Block.ok.part holds28_1 0 665 (by decide +kernel)))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.part data28_0 2010 1330)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 2010 1330 (by decide +kernel))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.part data28_0 804 1206)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 804 1206 (by decide +kernel))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 804)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 804 (by decide +kernel))

theorem holds26_14 : Block.ok 16 data26_14 :=
  Block.pass (b := (Block.part data27_9 780 2929)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_9 780 2929 (by decide +kernel))

theorem holds26_13 : Block.ok 16 data26_13 :=
  Block.pass (b := (Block.add (Block.part data27_8 1067 2642) (Block.part data27_9 0 780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_8 1067 2642 (by decide +kernel)) (Block.ok.part holds27_9 0 780 (by decide +kernel)))

theorem holds26_12 : Block.ok 16 data26_12 :=
  Block.pass (b := (Block.add (Block.part data27_7 1141 2567) (Block.part data27_8 0 1067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_7 1141 2567 (by decide +kernel)) (Block.ok.part holds27_8 0 1067 (by decide +kernel)))

theorem holds26_11 : Block.ok 16 data26_11 :=
  Block.pass (b := (Block.add (Block.part data27_6 1249 2460) (Block.part data27_7 0 1141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_6 1249 2460 (by decide +kernel)) (Block.ok.part holds27_7 0 1141 (by decide +kernel)))

theorem holds26_10 : Block.ok 16 data26_10 :=
  Block.pass (b := (Block.add (Block.part data27_5 1325 2383) (Block.part data27_6 0 1249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 1325 2383 (by decide +kernel)) (Block.ok.part holds27_6 0 1249 (by decide +kernel)))

theorem holds26_9 : Block.ok 16 data26_9 :=
  Block.pass (b := (Block.add (Block.part data27_4 2004 1705) (Block.part data27_5 0 1325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 2004 1705 (by decide +kernel)) (Block.ok.part holds27_5 0 1325 (by decide +kernel)))

theorem holds26_8 : Block.ok 16 data26_8 :=
  Block.pass (b := (Block.add (Block.part data27_3 3642 67) (Block.part data27_4 0 2004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 3642 67 (by decide +kernel)) (Block.ok.part holds27_4 0 2004 (by decide +kernel)))

theorem holds26_7 : Block.ok 16 data26_7 :=
  Block.pass (b := (Block.part data27_3 1647 1995)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_3 1647 1995 (by decide +kernel))

theorem holds26_6 : Block.ok 16 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_2 3386 322) (Block.part data27_3 0 1647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 3386 322 (by decide +kernel)) (Block.ok.part holds27_3 0 1647 (by decide +kernel)))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.part data27_2 1357 2029)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_2 1357 2029 (by decide +kernel))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_1 3332 377) (Block.part data27_2 0 1357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 3332 377 (by decide +kernel)) (Block.ok.part holds27_2 0 1357 (by decide +kernel)))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.part data27_1 1737 1595)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_1 1737 1595 (by decide +kernel))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_0 3646 62) (Block.part data27_1 0 1737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 3646 62 (by decide +kernel)) (Block.ok.part holds27_1 0 1737 (by decide +kernel)))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.part data27_0 1811 1835)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 1811 1835 (by decide +kernel))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1811)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1811 (by decide +kernel))

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.part data26_14 1860 2113)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_14 1860 2113 (by decide +kernel))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.add (Block.part data26_13 3031 942) (Block.part data26_14 0 1860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_13 3031 942 (by decide +kernel)) (Block.ok.part holds26_14 0 1860 (by decide +kernel)))

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part data26_12 3762 211) (Block.part data26_13 0 3031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_12 3762 211 (by decide +kernel)) (Block.ok.part holds26_13 0 3031 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.part data26_12 138 3624)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_12 138 3624 (by decide +kernel))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.add (Block.part data26_11 129 3844) (Block.part data26_12 0 138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_11 129 3844 (by decide +kernel)) (Block.ok.part holds26_12 0 138 (by decide +kernel)))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.add (Block.part data26_10 134 3839) (Block.part data26_11 0 129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_10 134 3839 (by decide +kernel)) (Block.ok.part holds26_11 0 129 (by decide +kernel)))

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.add (Block.part data26_9 599 3374) (Block.part data26_10 0 134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_9 599 3374 (by decide +kernel)) (Block.ok.part holds26_10 0 134 (by decide +kernel)))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.add (Block.part data26_8 1490 2483) (Block.part data26_9 0 599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_8 1490 2483 (by decide +kernel)) (Block.ok.part holds26_9 0 599 (by decide +kernel)))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.add (Block.part data26_7 2504 1469) (Block.part data26_8 0 1490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 2504 1469 (by decide +kernel)) (Block.ok.part holds26_8 0 1490 (by decide +kernel)))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_6 3753 220) (Block.part data26_7 0 2504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 3753 220 (by decide +kernel)) (Block.ok.part holds26_7 0 2504 (by decide +kernel)))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.part data26_6 1431 2322)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_6 1431 2322 (by decide +kernel))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.add (Block.part data26_5 2847 1126) (Block.part data26_6 0 1431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 2847 1126 (by decide +kernel)) (Block.ok.part holds26_6 0 1431 (by decide +kernel)))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.part data26_5 248 2599)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_5 248 2599 (by decide +kernel))
