module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S001.Data

/-! Terminal root 20. The kernel checks every transition on 158,675 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds30_0 : Block.ok 20 data30_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds29_0 : Block.ok 20 data29_0 :=
  Block.pass (b := data30_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds30_0

theorem holds28_0 : Block.ok 20 data28_0 :=
  Block.pass (b := data29_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds29_0

theorem holds27_0 : Block.ok 20 data27_0 :=
  Block.pass (b := data28_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds28_0

theorem holds26_0 : Block.ok 20 data26_0 :=
  Block.pass (b := data27_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds27_0

theorem holds25_1 : Block.ok 20 data25_1 :=
  Block.pass (b := (Block.part data26_0 1644 1582)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 1644 1582 (by decide +kernel))

theorem holds25_0 : Block.ok 20 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1644)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1644 (by decide +kernel))

theorem holds24_3 : Block.ok 20 data24_3 :=
  Block.pass (b := (Block.part data25_1 1521 2214)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_1 1521 2214 (by decide +kernel))

theorem holds24_2 : Block.ok 20 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_0 2996 739) (Block.part data25_1 0 1521))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2996 739 (by decide +kernel)) (Block.ok.part holds25_1 0 1521 (by decide +kernel)))

theorem holds24_1 : Block.ok 20 data24_1 :=
  Block.pass (b := (Block.part data25_0 1233 1763)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 1233 1763 (by decide +kernel))

theorem holds24_0 : Block.ok 20 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1233)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1233 (by decide +kernel))

theorem holds23_5 : Block.ok 20 data23_5 :=
  Block.pass (b := (Block.part data24_3 543 2932)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_3 543 2932 (by decide +kernel))

theorem holds23_4 : Block.ok 20 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_2 1487 1988) (Block.part data24_3 0 543))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1487 1988 (by decide +kernel)) (Block.ok.part holds24_3 0 543 (by decide +kernel)))

theorem holds23_3 : Block.ok 20 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_1 2284 1191) (Block.part data24_2 0 1487))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 2284 1191 (by decide +kernel)) (Block.ok.part holds24_2 0 1487 (by decide +kernel)))

theorem holds23_2 : Block.ok 20 data23_2 :=
  Block.pass (b := (Block.part data24_1 91 2193)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 91 2193 (by decide +kernel))

theorem holds23_1 : Block.ok 20 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 1708 1766) (Block.part data24_1 0 91))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 1708 1766 (by decide +kernel)) (Block.ok.part holds24_1 0 91 (by decide +kernel)))

theorem holds23_0 : Block.ok 20 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 1708)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 1708 (by decide +kernel))

theorem holds22_8 : Block.ok 20 data22_8 :=
  Block.pass (b := (Block.part data23_5 577 3052)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_5 577 3052 (by decide +kernel))

theorem holds22_7 : Block.ok 20 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_4 1666 1963) (Block.part data23_5 0 577))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1666 1963 (by decide +kernel)) (Block.ok.part holds23_5 0 577 (by decide +kernel)))

theorem holds22_6 : Block.ok 20 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_3 2775 854) (Block.part data23_4 0 1666))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2775 854 (by decide +kernel)) (Block.ok.part holds23_4 0 1666 (by decide +kernel)))

theorem holds22_5 : Block.ok 20 data22_5 :=
  Block.pass (b := (Block.part data23_3 339 2436)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_3 339 2436 (by decide +kernel))

theorem holds22_4 : Block.ok 20 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 1505 2124) (Block.part data23_3 0 339))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 1505 2124 (by decide +kernel)) (Block.ok.part holds23_3 0 339 (by decide +kernel)))

theorem holds22_3 : Block.ok 20 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_1 2978 651) (Block.part data23_2 0 1505))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2978 651 (by decide +kernel)) (Block.ok.part holds23_2 0 1505 (by decide +kernel)))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.part data23_1 473 2505)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 473 2505 (by decide +kernel))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 1943 1686) (Block.part data23_1 0 473))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 1943 1686 (by decide +kernel)) (Block.ok.part holds23_1 0 473 (by decide +kernel)))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 1943)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 1943 (by decide +kernel))

theorem holds21_12 : Block.ok 20 data21_12 :=
  Block.pass (b := (Block.part data22_8 250 3461)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_8 250 3461 (by decide +kernel))

theorem holds21_11 : Block.ok 20 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_7 1017 2693) (Block.part data22_8 0 250))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 1017 2693 (by decide +kernel)) (Block.ok.part holds22_8 0 250 (by decide +kernel)))

theorem holds21_10 : Block.ok 20 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_6 1980 1730) (Block.part data22_7 0 1017))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1980 1730 (by decide +kernel)) (Block.ok.part holds22_7 0 1017 (by decide +kernel)))

theorem holds21_9 : Block.ok 20 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_5 2994 716) (Block.part data22_6 0 1980))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2994 716 (by decide +kernel)) (Block.ok.part holds22_6 0 1980 (by decide +kernel)))

theorem holds21_8 : Block.ok 20 data21_8 :=
  Block.pass (b := (Block.part data22_5 303 2691)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_5 303 2691 (by decide +kernel))

theorem holds21_7 : Block.ok 20 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_4 1116 2594) (Block.part data22_5 0 303))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1116 2594 (by decide +kernel)) (Block.ok.part holds22_5 0 303 (by decide +kernel)))

theorem holds21_6 : Block.ok 20 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_3 2145 1565) (Block.part data22_4 0 1116))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2145 1565 (by decide +kernel)) (Block.ok.part holds22_4 0 1116 (by decide +kernel)))

theorem holds21_5 : Block.ok 20 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_2 3517 193) (Block.part data22_3 0 2145))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3517 193 (by decide +kernel)) (Block.ok.part holds22_3 0 2145 (by decide +kernel)))

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.part data22_2 1159 2358)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 1159 2358 (by decide +kernel))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 2764 946) (Block.part data22_2 0 1159))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2764 946 (by decide +kernel)) (Block.ok.part holds22_2 0 1159 (by decide +kernel)))

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.part data22_1 334 2430)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 334 2430 (by decide +kernel))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2068 1642) (Block.part data22_1 0 334))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2068 1642 (by decide +kernel)) (Block.ok.part holds22_1 0 334 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2068)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2068 (by decide +kernel))

theorem holds20_18 : Block.ok 20 data20_18 :=
  Block.pass (b := (Block.part data21_12 551 3292)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_12 551 3292 (by decide +kernel))

theorem holds20_17 : Block.ok 20 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_11 1307 2536) (Block.part data21_12 0 551))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 1307 2536 (by decide +kernel)) (Block.ok.part holds21_12 0 551 (by decide +kernel)))

theorem holds20_16 : Block.ok 20 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_10 2512 1331) (Block.part data21_11 0 1307))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2512 1331 (by decide +kernel)) (Block.ok.part holds21_11 0 1307 (by decide +kernel)))

theorem holds20_15 : Block.ok 20 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_9 3684 159) (Block.part data21_10 0 2512))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3684 159 (by decide +kernel)) (Block.ok.part holds21_10 0 2512 (by decide +kernel)))

theorem holds20_14 : Block.ok 20 data20_14 :=
  Block.pass (b := (Block.part data21_9 990 2694)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_9 990 2694 (by decide +kernel))

theorem holds20_13 : Block.ok 20 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_8 2127 1716) (Block.part data21_9 0 990))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 2127 1716 (by decide +kernel)) (Block.ok.part holds21_9 0 990 (by decide +kernel)))

theorem holds20_12 : Block.ok 20 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_7 3228 615) (Block.part data21_8 0 2127))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 3228 615 (by decide +kernel)) (Block.ok.part holds21_8 0 2127 (by decide +kernel)))
