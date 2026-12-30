module

public import PeakReview.Proofs.Press18.Part00044

/-! Terminal root 18. The kernel checks every transition on 165,212 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press18
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_9 : Block.ok 18 data25_9 :=
  Block.pass (b := (Block.add (Block.part data26_11 2612 1370) (Block.part data26_12 0 3899))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_11 2612 1370 (by decide +kernel)) (Block.ok.part holds26_12 0 3899 (by decide +kernel)))

theorem holds25_8 : Block.ok 18 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_10 1296 2687) (Block.part data26_11 0 2612))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_10 1296 2687 (by decide +kernel)) (Block.ok.part holds26_11 0 2612 (by decide +kernel)))

theorem holds25_7 : Block.ok 18 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_8 3980 3) (Block.add data26_9 (Block.part data26_10 0 1296)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_8 3980 3 (by decide +kernel)) (Block.ok.add holds26_9 (Block.ok.part holds26_10 0 1296 (by decide +kernel))))

theorem holds25_6 : Block.ok 18 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_7 2758 1224) (Block.part data26_8 0 3980))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 2758 1224 (by decide +kernel)) (Block.ok.part holds26_8 0 3980 (by decide +kernel)))

theorem holds25_5 : Block.ok 18 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_6 1476 2506) (Block.part data26_7 0 2758))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 1476 2506 (by decide +kernel)) (Block.ok.part holds26_7 0 2758 (by decide +kernel)))

theorem holds25_4 : Block.ok 18 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_5 368 3615) (Block.part data26_6 0 1476))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 368 3615 (by decide +kernel)) (Block.ok.part holds26_6 0 1476 (by decide +kernel)))

theorem holds25_3 : Block.ok 18 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_3 3078 904) (Block.add data26_4 (Block.part data26_5 0 368)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 3078 904 (by decide +kernel)) (Block.ok.add holds26_4 (Block.ok.part holds26_5 0 368 (by decide +kernel))))

theorem holds25_2 : Block.ok 18 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_2 2075 1908) (Block.part data26_3 0 3078))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 2075 1908 (by decide +kernel)) (Block.ok.part holds26_3 0 3078 (by decide +kernel)))

theorem holds25_1 : Block.ok 18 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_1 1048 2934) (Block.part data26_2 0 2075))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 1048 2934 (by decide +kernel)) (Block.ok.part holds26_2 0 2075 (by decide +kernel)))

theorem holds25_0 : Block.ok 18 data25_0 :=
  Block.pass (b := (Block.add data26_0 (Block.part data26_1 0 1048))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add holds26_0 (Block.ok.part holds26_1 0 1048 (by decide +kernel)))

theorem holds24_13 : Block.ok 18 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_15 3746 307) data25_16)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 3746 307 (by decide +kernel)) holds25_16)

theorem holds24_12 : Block.ok 18 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_14 3296 757) (Block.part data25_15 0 3746))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 3296 757 (by decide +kernel)) (Block.ok.part holds25_15 0 3746 (by decide +kernel)))

theorem holds24_11 : Block.ok 18 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_13 2619 1434) (Block.part data25_14 0 3296))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 2619 1434 (by decide +kernel)) (Block.ok.part holds25_14 0 3296 (by decide +kernel)))

theorem holds24_10 : Block.ok 18 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_12 1769 2284) (Block.part data25_13 0 2619))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 1769 2284 (by decide +kernel)) (Block.ok.part holds25_13 0 2619 (by decide +kernel)))

theorem holds24_9 : Block.ok 18 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_11 957 3095) (Block.part data25_12 0 1769))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 957 3095 (by decide +kernel)) (Block.ok.part holds25_12 0 1769 (by decide +kernel)))

theorem holds24_8 : Block.ok 18 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_10 62 3991) (Block.part data25_11 0 957))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 62 3991 (by decide +kernel)) (Block.ok.part holds25_11 0 957 (by decide +kernel)))

theorem holds24_7 : Block.ok 18 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_8 3145 908) (Block.add data25_9 (Block.part data25_10 0 62)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 3145 908 (by decide +kernel)) (Block.ok.add holds25_9 (Block.ok.part holds25_10 0 62 (by decide +kernel))))

theorem holds24_6 : Block.ok 18 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_7 2207 1846) (Block.part data25_8 0 3145))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 2207 1846 (by decide +kernel)) (Block.ok.part holds25_8 0 3145 (by decide +kernel)))

theorem holds24_5 : Block.ok 18 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_6 1233 2820) (Block.part data25_7 0 2207))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 1233 2820 (by decide +kernel)) (Block.ok.part holds25_7 0 2207 (by decide +kernel)))

theorem holds24_4 : Block.ok 18 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_5 271 3781) (Block.part data25_6 0 1233))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 271 3781 (by decide +kernel)) (Block.ok.part holds25_6 0 1233 (by decide +kernel)))

theorem holds24_3 : Block.ok 18 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_3 3224 829) (Block.add data25_4 (Block.part data25_5 0 271)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 3224 829 (by decide +kernel)) (Block.ok.add holds25_4 (Block.ok.part holds25_5 0 271 (by decide +kernel))))

theorem holds24_2 : Block.ok 18 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_2 2248 1805) (Block.part data25_3 0 3224))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 2248 1805 (by decide +kernel)) (Block.ok.part holds25_3 0 3224 (by decide +kernel)))

theorem holds24_1 : Block.ok 18 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_1 1282 2771) (Block.part data25_2 0 2248))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 1282 2771 (by decide +kernel)) (Block.ok.part holds25_2 0 2248 (by decide +kernel)))

theorem holds24_0 : Block.ok 18 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 1282))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 1282 (by decide +kernel)))

theorem holds23_13 : Block.ok 18 data23_13 :=
  Block.pass (b := (Block.part data24_13 930 3020)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_13 930 3020 (by decide +kernel))

theorem holds23_12 : Block.ok 18 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_12 1595 2355) (Block.part data24_13 0 930))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 1595 2355 (by decide +kernel)) (Block.ok.part holds24_13 0 930 (by decide +kernel)))

theorem holds23_11 : Block.ok 18 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_11 1798 2151) (Block.part data24_12 0 1595))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 1798 2151 (by decide +kernel)) (Block.ok.part holds24_12 0 1595 (by decide +kernel)))

theorem holds23_10 : Block.ok 18 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_10 1691 2259) (Block.part data24_11 0 1798))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 1691 2259 (by decide +kernel)) (Block.ok.part holds24_11 0 1798 (by decide +kernel)))

theorem holds23_9 : Block.ok 18 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_9 1511 2438) (Block.part data24_10 0 1691))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 1511 2438 (by decide +kernel)) (Block.ok.part holds24_10 0 1691 (by decide +kernel)))

theorem holds23_8 : Block.ok 18 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_8 1469 2481) (Block.part data24_9 0 1511))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 1469 2481 (by decide +kernel)) (Block.ok.part holds24_9 0 1511 (by decide +kernel)))

theorem holds23_7 : Block.ok 18 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_7 1452 2497) (Block.part data24_8 0 1469))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 1452 2497 (by decide +kernel)) (Block.ok.part holds24_8 0 1469 (by decide +kernel)))

theorem holds23_6 : Block.ok 18 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_6 1456 2494) (Block.part data24_7 0 1452))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 1456 2494 (by decide +kernel)) (Block.ok.part holds24_7 0 1452 (by decide +kernel)))

theorem holds23_5 : Block.ok 18 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_5 1386 2564) (Block.part data24_6 0 1456))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1386 2564 (by decide +kernel)) (Block.ok.part holds24_6 0 1456 (by decide +kernel)))

theorem holds23_4 : Block.ok 18 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_4 1289 2660) (Block.part data24_5 0 1386))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1289 2660 (by decide +kernel)) (Block.ok.part holds24_5 0 1386 (by decide +kernel)))

theorem holds23_3 : Block.ok 18 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_3 1064 2886) (Block.part data24_4 0 1289))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 1064 2886 (by decide +kernel)) (Block.ok.part holds24_4 0 1289 (by decide +kernel)))

theorem holds23_2 : Block.ok 18 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_2 811 3138) (Block.part data24_3 0 1064))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 811 3138 (by decide +kernel)) (Block.ok.part holds24_3 0 1064 (by decide +kernel)))

theorem holds23_1 : Block.ok 18 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_1 458 3492) (Block.part data24_2 0 811))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 458 3492 (by decide +kernel)) (Block.ok.part holds24_2 0 811 (by decide +kernel)))

theorem holds23_0 : Block.ok 18 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 458))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 458 (by decide +kernel)))

theorem holds22_15 : Block.ok 18 data22_15 :=
  Block.pass (b := (Block.part data23_13 877 2958)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_13 877 2958 (by decide +kernel))

theorem holds22_14 : Block.ok 18 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_12 1709 2125) (Block.part data23_13 0 877))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 1709 2125 (by decide +kernel)) (Block.ok.part holds23_13 0 877 (by decide +kernel)))

theorem holds22_13 : Block.ok 18 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_11 2299 1535) (Block.part data23_12 0 1709))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 2299 1535 (by decide +kernel)) (Block.ok.part holds23_12 0 1709 (by decide +kernel)))

theorem holds22_12 : Block.ok 18 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_10 2871 963) (Block.part data23_11 0 2299))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 2871 963 (by decide +kernel)) (Block.ok.part holds23_11 0 2299 (by decide +kernel)))
