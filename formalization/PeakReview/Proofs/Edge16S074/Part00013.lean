module

public import PeakReview.Proofs.Edge16S074.Part00006

/-! Terminal root 16. The kernel checks every transition on 163,110 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S074
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_7 3095 677) (Block.part data26_8 0 3450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 3095 677 (by decide +kernel)) (Block.ok.part holds26_8 0 3450 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_6 2449 1322) (Block.part data26_7 0 3095))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 2449 1322 (by decide +kernel)) (Block.ok.part holds26_7 0 3095 (by decide +kernel)))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_5 1310 2461) (Block.part data26_6 0 2449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 1310 2461 (by decide +kernel)) (Block.ok.part holds26_6 0 2449 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_4 53 3719) (Block.part data26_5 0 1310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 53 3719 (by decide +kernel)) (Block.ok.part holds26_5 0 1310 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_2 2539 1233) (Block.add data26_3 (Block.part data26_4 0 53)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 2539 1233 (by decide +kernel)) (Block.ok.add holds26_3 (Block.ok.part holds26_4 0 53 (by decide +kernel))))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_1 1191 2580) (Block.part data26_2 0 2539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 1191 2580 (by decide +kernel)) (Block.ok.part holds26_2 0 2539 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.add data26_0 (Block.part data26_1 0 1191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds26_0 (Block.ok.part holds26_1 0 1191 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_6 3303 385) data25_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 3303 385 (by decide +kernel)) holds25_7)

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_5 2186 1502) (Block.part data25_6 0 3303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 2186 1502 (by decide +kernel)) (Block.ok.part holds25_6 0 3303 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_4 1001 2687) (Block.part data25_5 0 2186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 1001 2687 (by decide +kernel)) (Block.ok.part holds25_5 0 2186 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_2 3262 426) (Block.add data25_3 (Block.part data25_4 0 1001)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 3262 426 (by decide +kernel)) (Block.ok.add holds25_3 (Block.ok.part holds25_4 0 1001 (by decide +kernel))))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_1 1780 1908) (Block.part data25_2 0 3262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 1780 1908 (by decide +kernel)) (Block.ok.part holds25_2 0 3262 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 1780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 1780 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.part data24_5 981 2809)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_5 981 2809 (by decide +kernel))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_4 1553 2237) (Block.part data24_5 0 981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1553 2237 (by decide +kernel)) (Block.ok.part holds24_5 0 981 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_3 2310 1479) (Block.part data24_4 0 1553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 2310 1479 (by decide +kernel)) (Block.ok.part holds24_4 0 1553 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_2 1954 1836) (Block.part data24_3 0 2310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1954 1836 (by decide +kernel)) (Block.ok.part holds24_3 0 2310 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_1 1218 2572) (Block.part data24_2 0 1954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 1218 2572 (by decide +kernel)) (Block.ok.part holds24_2 0 1954 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 1218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 1218 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.part data23_5 1773 2194)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_5 1773 2194 (by decide +kernel))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_4 3542 424) (Block.part data23_5 0 1773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3542 424 (by decide +kernel)) (Block.ok.part holds23_5 0 1773 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.part data23_4 1097 2445)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_4 1097 2445 (by decide +kernel))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 2565 1401) (Block.part data23_4 0 1097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2565 1401 (by decide +kernel)) (Block.ok.part holds23_4 0 1097 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.part data23_3 707 1858)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_3 707 1858 (by decide +kernel))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 2371 1595) (Block.part data23_3 0 707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2371 1595 (by decide +kernel)) (Block.ok.part holds23_3 0 707 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 3338 628) (Block.part data23_2 0 2371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3338 628 (by decide +kernel)) (Block.ok.part holds23_2 0 2371 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3882 84) (Block.part data23_1 0 3338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3882 84 (by decide +kernel)) (Block.ok.part holds23_1 0 3338 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3882)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3882 (by decide +kernel))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.part data22_8 1350 2485)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_8 1350 2485 (by decide +kernel))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_7 2701 1134) (Block.part data22_8 0 1350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2701 1134 (by decide +kernel)) (Block.ok.part holds22_8 0 1350 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_6 3322 513) (Block.part data22_7 0 2701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 3322 513 (by decide +kernel)) (Block.ok.part holds22_7 0 2701 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.part data22_6 351 2971)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_6 351 2971 (by decide +kernel))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_5 1505 2330) (Block.part data22_6 0 351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1505 2330 (by decide +kernel)) (Block.ok.part holds22_6 0 351 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_4 3025 809) (Block.part data22_5 0 1505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3025 809 (by decide +kernel)) (Block.ok.part holds22_5 0 1505 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.part data22_4 919 2106)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 919 2106 (by decide +kernel))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 2742 1093) (Block.part data22_4 0 919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2742 1093 (by decide +kernel)) (Block.ok.part holds22_4 0 919 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.part data22_3 342 2400)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 342 2400 (by decide +kernel))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 1511 2324) (Block.part data22_3 0 342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 1511 2324 (by decide +kernel)) (Block.ok.part holds22_3 0 342 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2571 1264) (Block.part data22_2 0 1511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2571 1264 (by decide +kernel)) (Block.ok.part holds22_2 0 1511 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3399 435) (Block.part data22_1 0 2571))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3399 435 (by decide +kernel)) (Block.ok.part holds22_1 0 2571 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3399)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3399 (by decide +kernel))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.part data21_12 1657 2373)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_12 1657 2373 (by decide +kernel))
