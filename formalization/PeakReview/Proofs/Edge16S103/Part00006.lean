module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S103.Data

/-! Terminal root 16. The kernel checks every transition on 164,731 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S103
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

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.part data28_0 2076 1197)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 2076 1197 (by decide +kernel))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.part data28_0 814 1262)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 814 1262 (by decide +kernel))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 814)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 814 (by decide +kernel))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.part data27_2 631 2169)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_2 631 2169 (by decide +kernel))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_1 1212 1588) (Block.part data27_2 0 631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 1212 1588 (by decide +kernel)) (Block.ok.part holds27_2 0 631 (by decide +kernel)))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 1854 945) (Block.part data27_1 0 1212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 1854 945 (by decide +kernel)) (Block.ok.part holds27_1 0 1212 (by decide +kernel)))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1854)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1854 (by decide +kernel))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.part data26_3 1153 2662)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_3 1153 2662 (by decide +kernel))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_2 2068 1747) (Block.part data26_3 0 1153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 2068 1747 (by decide +kernel)) (Block.ok.part holds26_3 0 1153 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_1 3238 577) (Block.part data26_2 0 2068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 3238 577 (by decide +kernel)) (Block.ok.part holds26_2 0 2068 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.part data26_1 828 2410)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 828 2410 (by decide +kernel))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 2274 1541) (Block.part data26_1 0 828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 2274 1541 (by decide +kernel)) (Block.ok.part holds26_1 0 828 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 2274)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 2274 (by decide +kernel))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.part data25_5 420 3258)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_5 420 3258 (by decide +kernel))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_4 573 3104) (Block.part data25_5 0 420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 573 3104 (by decide +kernel)) (Block.ok.part holds25_5 0 420 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_3 1071 2607) (Block.part data25_4 0 573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 1071 2607 (by decide +kernel)) (Block.ok.part holds25_4 0 573 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 1336 2341) (Block.part data25_3 0 1071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 1336 2341 (by decide +kernel)) (Block.ok.part holds25_3 0 1071 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 2082 1596) (Block.part data25_2 0 1336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2082 1596 (by decide +kernel)) (Block.ok.part holds25_2 0 1336 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 2843 834) (Block.part data25_1 0 2082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2843 834 (by decide +kernel)) (Block.ok.part holds25_1 0 2082 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 2843)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 2843 (by decide +kernel))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.part data24_6 698 3333)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_6 698 3333 (by decide +kernel))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_5 692 3339) (Block.part data24_6 0 698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 692 3339 (by decide +kernel)) (Block.ok.part holds24_6 0 698 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_4 1111 2919) (Block.part data24_5 0 692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1111 2919 (by decide +kernel)) (Block.ok.part holds24_5 0 692 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 1429 2602) (Block.part data24_4 0 1111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 1429 2602 (by decide +kernel)) (Block.ok.part holds24_4 0 1111 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 1784 2246) (Block.part data24_3 0 1429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1784 2246 (by decide +kernel)) (Block.ok.part holds24_3 0 1429 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 2411 1620) (Block.part data24_2 0 1784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 2411 1620 (by decide +kernel)) (Block.ok.part holds24_2 0 1784 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2973 1057) (Block.part data24_1 0 2411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2973 1057 (by decide +kernel)) (Block.ok.part holds24_1 0 2411 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2973)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2973 (by decide +kernel))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.part data23_7 970 2955)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_7 970 2955 (by decide +kernel))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_6 1063 2861) (Block.part data23_7 0 970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 1063 2861 (by decide +kernel)) (Block.ok.part holds23_7 0 970 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 1360 2565) (Block.part data23_6 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 1360 2565 (by decide +kernel)) (Block.ok.part holds23_6 0 1063 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 1853 2071) (Block.part data23_5 0 1360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1853 2071 (by decide +kernel)) (Block.ok.part holds23_5 0 1360 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 2031 1893) (Block.part data23_4 0 1853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2031 1893 (by decide +kernel)) (Block.ok.part holds23_4 0 1853 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 2327 1598) (Block.part data23_3 0 2031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2327 1598 (by decide +kernel)) (Block.ok.part holds23_3 0 2031 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 2912 1012) (Block.part data23_2 0 2327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2912 1012 (by decide +kernel)) (Block.ok.part holds23_2 0 2327 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3276 648) (Block.part data23_1 0 2912))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3276 648 (by decide +kernel)) (Block.ok.part holds23_1 0 2912 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3276)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3276 (by decide +kernel))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.part data22_8 1772 2211)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_8 1772 2211 (by decide +kernel))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_7 3126 856) (Block.part data22_8 0 1772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 3126 856 (by decide +kernel)) (Block.ok.part holds22_8 0 1772 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.part data22_7 292 2834)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 292 2834 (by decide +kernel))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_6 1606 2377) (Block.part data22_7 0 292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1606 2377 (by decide +kernel)) (Block.ok.part holds22_7 0 292 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_5 3119 863) (Block.part data22_6 0 1606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 3119 863 (by decide +kernel)) (Block.ok.part holds22_6 0 1606 (by decide +kernel)))
