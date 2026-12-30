module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S027.Data

/-! Terminal root 16. The kernel checks every transition on 158,508 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S027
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

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := data29_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds29_0

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.part data28_0 651 658)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 651 658 (by decide +kernel))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 651)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 651 (by decide +kernel))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.part data27_1 653 1587)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_1 653 1587 (by decide +kernel))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 1148 1091) (Block.part data27_1 0 653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 1148 1091 (by decide +kernel)) (Block.ok.part holds27_1 0 653 (by decide +kernel)))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1148)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1148 (by decide +kernel))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.part data26_2 1348 2256)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_2 1348 2256 (by decide +kernel))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_1 2588 1016) (Block.part data26_2 0 1348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 2588 1016 (by decide +kernel)) (Block.ok.part holds26_2 0 1348 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.part data26_1 247 2341)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 247 2341 (by decide +kernel))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 1645 1959) (Block.part data26_1 0 247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 1645 1959 (by decide +kernel)) (Block.ok.part holds26_1 0 247 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1645)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1645 (by decide +kernel))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.part data25_4 1157 2414)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_4 1157 2414 (by decide +kernel))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_3 2238 1332) (Block.part data25_4 0 1157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 2238 1332 (by decide +kernel)) (Block.ok.part holds25_4 0 1157 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_2 2874 696) (Block.part data25_3 0 2238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 2874 696 (by decide +kernel)) (Block.ok.part holds25_3 0 2238 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_1 3538 32) (Block.part data25_2 0 2874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 3538 32 (by decide +kernel)) (Block.ok.part holds25_2 0 2874 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.part data25_1 860 2678)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_1 860 2678 (by decide +kernel))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 2014 1556) (Block.part data25_1 0 860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2014 1556 (by decide +kernel)) (Block.ok.part holds25_1 0 860 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 2014)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 2014 (by decide +kernel))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.part data24_6 858 2784)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_6 858 2784 (by decide +kernel))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_5 1485 2156) (Block.part data24_6 0 858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1485 2156 (by decide +kernel)) (Block.ok.part holds24_6 0 858 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_4 1591 2050) (Block.part data24_5 0 1485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1591 2050 (by decide +kernel)) (Block.ok.part holds24_5 0 1485 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 1740 1902) (Block.part data24_4 0 1591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 1740 1902 (by decide +kernel)) (Block.ok.part holds24_4 0 1591 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 1842 1799) (Block.part data24_3 0 1740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1842 1799 (by decide +kernel)) (Block.ok.part holds24_3 0 1740 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 2119 1522) (Block.part data24_2 0 1842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 2119 1522 (by decide +kernel)) (Block.ok.part holds24_2 0 1842 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2756 885) (Block.part data24_1 0 2119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2756 885 (by decide +kernel)) (Block.ok.part holds24_1 0 2119 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2756)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2756 (by decide +kernel))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.part data23_7 905 2777)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_7 905 2777 (by decide +kernel))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_6 1769 1912) (Block.part data23_7 0 905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 1769 1912 (by decide +kernel)) (Block.ok.part holds23_7 0 905 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_5 2343 1339) (Block.part data23_6 0 1769))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2343 1339 (by decide +kernel)) (Block.ok.part holds23_6 0 1769 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_4 2681 1000) (Block.part data23_5 0 2343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 2681 1000 (by decide +kernel)) (Block.ok.part holds23_5 0 2343 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 2846 835) (Block.part data23_4 0 2681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2846 835 (by decide +kernel)) (Block.ok.part holds23_4 0 2681 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 3237 445) (Block.part data23_3 0 2846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3237 445 (by decide +kernel)) (Block.ok.part holds23_3 0 2846 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.part data23_2 392 2845)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 392 2845 (by decide +kernel))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 1180 2501) (Block.part data23_2 0 392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1180 2501 (by decide +kernel)) (Block.ok.part holds23_2 0 392 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2346 1335) (Block.part data23_1 0 1180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2346 1335 (by decide +kernel)) (Block.ok.part holds23_1 0 1180 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2346)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2346 (by decide +kernel))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.part data22_9 1083 2755)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_9 1083 2755 (by decide +kernel))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_8 2373 1465) (Block.part data22_9 0 1083))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 2373 1465 (by decide +kernel)) (Block.ok.part holds22_9 0 1083 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_7 3650 188) (Block.part data22_8 0 2373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 3650 188 (by decide +kernel)) (Block.ok.part holds22_8 0 2373 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.part data22_7 809 2841)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 809 2841 (by decide +kernel))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_6 1606 2232) (Block.part data22_7 0 809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1606 2232 (by decide +kernel)) (Block.ok.part holds22_7 0 809 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_5 2392 1446) (Block.part data22_6 0 1606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2392 1446 (by decide +kernel)) (Block.ok.part holds22_6 0 1606 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_4 3169 669) (Block.part data22_5 0 2392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3169 669 (by decide +kernel)) (Block.ok.part holds22_5 0 2392 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.part data22_4 140 3029)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 140 3029 (by decide +kernel))
