module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S008.Data

/-! Terminal root 20. The kernel checks every transition on 161,048 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds29_0 : Block.ok 20 data29_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds28_0 : Block.ok 20 data28_0 :=
  Block.pass (b := data29_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds29_0

theorem holds27_0 : Block.ok 20 data27_0 :=
  Block.pass (b := data28_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds28_0

theorem holds26_1 : Block.ok 20 data26_1 :=
  Block.pass (b := (Block.part data27_0 1101 1109)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 1101 1109 (by decide +kernel))

theorem holds26_0 : Block.ok 20 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1101)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1101 (by decide +kernel))

theorem holds25_4 : Block.ok 20 data25_4 :=
  Block.pass (b := (Block.part data26_1 2461 1261)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 2461 1261 (by decide +kernel))

theorem holds25_3 : Block.ok 20 data25_3 :=
  Block.pass (b := (Block.part data26_1 859 1602)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 859 1602 (by decide +kernel))

theorem holds25_2 : Block.ok 20 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_0 3022 700) (Block.part data26_1 0 859))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 3022 700 (by decide +kernel)) (Block.ok.part holds26_1 0 859 (by decide +kernel)))

theorem holds25_1 : Block.ok 20 data25_1 :=
  Block.pass (b := (Block.part data26_0 1245 1777)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 1245 1777 (by decide +kernel))

theorem holds25_0 : Block.ok 20 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1245)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1245 (by decide +kernel))

theorem holds24_8 : Block.ok 20 data24_8 :=
  Block.pass (b := (Block.part data25_4 1425 2261)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_4 1425 2261 (by decide +kernel))

theorem holds24_7 : Block.ok 20 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_3 2737 948) (Block.part data25_4 0 1425))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 2737 948 (by decide +kernel)) (Block.ok.part holds25_4 0 1425 (by decide +kernel)))

theorem holds24_6 : Block.ok 20 data24_6 :=
  Block.pass (b := (Block.part data25_3 484 2253)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_3 484 2253 (by decide +kernel))

theorem holds24_5 : Block.ok 20 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_2 2081 1604) (Block.part data25_3 0 484))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 2081 1604 (by decide +kernel)) (Block.ok.part holds25_3 0 484 (by decide +kernel)))

theorem holds24_4 : Block.ok 20 data24_4 :=
  Block.pass (b := (Block.part data25_2 72 2009)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_2 72 2009 (by decide +kernel))

theorem holds24_3 : Block.ok 20 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_1 2083 1602) (Block.part data25_2 0 72))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2083 1602 (by decide +kernel)) (Block.ok.part holds25_2 0 72 (by decide +kernel)))

theorem holds24_2 : Block.ok 20 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_0 3417 268) (Block.part data25_1 0 2083))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 3417 268 (by decide +kernel)) (Block.ok.part holds25_1 0 2083 (by decide +kernel)))

theorem holds24_1 : Block.ok 20 data24_1 :=
  Block.pass (b := (Block.part data25_0 1667 1750)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 1667 1750 (by decide +kernel))

theorem holds24_0 : Block.ok 20 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1667)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1667 (by decide +kernel))

theorem holds23_12 : Block.ok 20 data23_12 :=
  Block.pass (b := (Block.part data24_8 756 3014)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_8 756 3014 (by decide +kernel))

theorem holds23_11 : Block.ok 20 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_7 1564 2206) (Block.part data24_8 0 756))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 1564 2206 (by decide +kernel)) (Block.ok.part holds24_8 0 756 (by decide +kernel)))

theorem holds23_10 : Block.ok 20 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_6 2302 1468) (Block.part data24_7 0 1564))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 2302 1468 (by decide +kernel)) (Block.ok.part holds24_7 0 1564 (by decide +kernel)))

theorem holds23_9 : Block.ok 20 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_5 3185 585) (Block.part data24_6 0 2302))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 3185 585 (by decide +kernel)) (Block.ok.part holds24_6 0 2302 (by decide +kernel)))

theorem holds23_8 : Block.ok 20 data23_8 :=
  Block.pass (b := (Block.part data24_5 508 2677)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_5 508 2677 (by decide +kernel))

theorem holds23_7 : Block.ok 20 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_4 1711 2059) (Block.part data24_5 0 508))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1711 2059 (by decide +kernel)) (Block.ok.part holds24_5 0 508 (by decide +kernel)))

theorem holds23_6 : Block.ok 20 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_3 2853 917) (Block.part data24_4 0 1711))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 2853 917 (by decide +kernel)) (Block.ok.part holds24_4 0 1711 (by decide +kernel)))

theorem holds23_5 : Block.ok 20 data23_5 :=
  Block.pass (b := (Block.part data24_3 246 2607)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_3 246 2607 (by decide +kernel))

theorem holds23_4 : Block.ok 20 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_2 1639 2131) (Block.part data24_3 0 246))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1639 2131 (by decide +kernel)) (Block.ok.part holds24_3 0 246 (by decide +kernel)))

theorem holds23_3 : Block.ok 20 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_1 2911 859) (Block.part data24_2 0 1639))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 2911 859 (by decide +kernel)) (Block.ok.part holds24_2 0 1639 (by decide +kernel)))

theorem holds23_2 : Block.ok 20 data23_2 :=
  Block.pass (b := (Block.part data24_1 400 2511)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 400 2511 (by decide +kernel))

theorem holds23_1 : Block.ok 20 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2035 1735) (Block.part data24_1 0 400))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2035 1735 (by decide +kernel)) (Block.ok.part holds24_1 0 400 (by decide +kernel)))

theorem holds23_0 : Block.ok 20 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2035)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2035 (by decide +kernel))

theorem holds22_17 : Block.ok 20 data22_17 :=
  Block.pass (b := (Block.part data23_12 807 2964)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_12 807 2964 (by decide +kernel))

theorem holds22_16 : Block.ok 20 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_11 1662 2108) (Block.part data23_12 0 807))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 1662 2108 (by decide +kernel)) (Block.ok.part holds23_12 0 807 (by decide +kernel)))

theorem holds22_15 : Block.ok 20 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_10 2264 1507) (Block.part data23_11 0 1662))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 2264 1507 (by decide +kernel)) (Block.ok.part holds23_11 0 1662 (by decide +kernel)))

theorem holds22_14 : Block.ok 20 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_9 2879 891) (Block.part data23_10 0 2264))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 2879 891 (by decide +kernel)) (Block.ok.part holds23_10 0 2264 (by decide +kernel)))

theorem holds22_13 : Block.ok 20 data22_13 :=
  Block.pass (b := (Block.part data23_9 32 2847)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_9 32 2847 (by decide +kernel))

theorem holds22_12 : Block.ok 20 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_8 1003 2768) (Block.part data23_9 0 32))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 1003 2768 (by decide +kernel)) (Block.ok.part holds23_9 0 32 (by decide +kernel)))

theorem holds22_11 : Block.ok 20 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_7 1973 1797) (Block.part data23_8 0 1003))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 1973 1797 (by decide +kernel)) (Block.ok.part holds23_8 0 1003 (by decide +kernel)))

theorem holds22_10 : Block.ok 20 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_6 2916 855) (Block.part data23_7 0 1973))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 2916 855 (by decide +kernel)) (Block.ok.part holds23_7 0 1973 (by decide +kernel)))

theorem holds22_9 : Block.ok 20 data22_9 :=
  Block.pass (b := (Block.part data23_6 187 2729)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_6 187 2729 (by decide +kernel))

theorem holds22_8 : Block.ok 20 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_5 1127 2643) (Block.part data23_6 0 187))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 1127 2643 (by decide +kernel)) (Block.ok.part holds23_6 0 187 (by decide +kernel)))

theorem holds22_7 : Block.ok 20 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_4 2391 1380) (Block.part data23_5 0 1127))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 2391 1380 (by decide +kernel)) (Block.ok.part holds23_5 0 1127 (by decide +kernel)))

theorem holds22_6 : Block.ok 20 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_3 3599 171) (Block.part data23_4 0 2391))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 3599 171 (by decide +kernel)) (Block.ok.part holds23_4 0 2391 (by decide +kernel)))

theorem holds22_5 : Block.ok 20 data22_5 :=
  Block.pass (b := (Block.part data23_3 857 2742)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_3 857 2742 (by decide +kernel))
