module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S015.Data

/-! Terminal root 16. The kernel checks every transition on 161,269 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S015
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := data28_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds28_0

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := data27_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds27_0

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.part data26_0 1044 1007)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 1044 1007 (by decide +kernel))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1044)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1044 (by decide +kernel))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.part data25_1 223 1952)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_1 223 1952 (by decide +kernel))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 223 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.part data24_1 1593 2061)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 1593 2061 (by decide +kernel))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2750 904) (Block.part data24_1 0 1593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2750 904 (by decide +kernel)) (Block.ok.part holds24_1 0 1593 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2750)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2750 (by decide +kernel))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.part data23_2 881 2670)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 881 2670 (by decide +kernel))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 1723 1827) (Block.part data23_2 0 881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1723 1827 (by decide +kernel)) (Block.ok.part holds23_2 0 881 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2723 827) (Block.part data23_1 0 1723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2723 827 (by decide +kernel)) (Block.ok.part holds23_1 0 1723 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2723)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2723 (by decide +kernel))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.part data22_3 1142 2618)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 1142 2618 (by decide +kernel))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 2427 1332) (Block.part data22_3 0 1142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2427 1332 (by decide +kernel)) (Block.ok.part holds22_3 0 1142 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 3736 23) (Block.part data22_2 0 2427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3736 23 (by decide +kernel)) (Block.ok.part holds22_2 0 2427 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 1411 2325)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 1411 2325 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2682 1077) (Block.part data22_1 0 1411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2682 1077 (by decide +kernel)) (Block.ok.part holds22_1 0 1411 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2682)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2682 (by decide +kernel))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.part data21_5 816 3016)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 816 3016 (by decide +kernel))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 1778 2054) (Block.part data21_5 0 816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1778 2054 (by decide +kernel)) (Block.ok.part holds21_5 0 816 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 2783 1048) (Block.part data21_4 0 1778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2783 1048 (by decide +kernel)) (Block.ok.part holds21_4 0 1778 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 3821 11) (Block.part data21_3 0 2783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3821 11 (by decide +kernel)) (Block.ok.part holds21_3 0 2783 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.part data21_2 1027 2794)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 1027 2794 (by decide +kernel))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2042 1790) (Block.part data21_2 0 1027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2042 1790 (by decide +kernel)) (Block.ok.part holds21_2 0 1027 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3091 740) (Block.part data21_1 0 2042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3091 740 (by decide +kernel)) (Block.ok.part holds21_1 0 2042 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3091)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3091 (by decide +kernel))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.part data20_7 540 3436)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_7 540 3436 (by decide +kernel))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 1022 2954) (Block.part data20_7 0 540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1022 2954 (by decide +kernel)) (Block.ok.part holds20_7 0 540 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 1448 2528) (Block.part data20_6 0 1022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1448 2528 (by decide +kernel)) (Block.ok.part holds20_6 0 1022 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 1784 2191) (Block.part data20_5 0 1448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1784 2191 (by decide +kernel)) (Block.ok.part holds20_5 0 1448 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 2175 1801) (Block.part data20_4 0 1784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2175 1801 (by decide +kernel)) (Block.ok.part holds20_4 0 1784 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 2687 1289) (Block.part data20_3 0 2175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2687 1289 (by decide +kernel)) (Block.ok.part holds20_3 0 2175 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 3031 945) (Block.part data20_2 0 2687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3031 945 (by decide +kernel)) (Block.ok.part holds20_2 0 2687 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3505 470) (Block.part data20_1 0 3031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3505 470 (by decide +kernel)) (Block.ok.part holds20_1 0 3031 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3505)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3505 (by decide +kernel))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_7 3661 174) data19_8)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3661 174 (by decide +kernel)) holds19_8)

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_6 3512 323) (Block.part data19_7 0 3661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3512 323 (by decide +kernel)) (Block.ok.part holds19_7 0 3661 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_5 3419 416) (Block.part data19_6 0 3512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3419 416 (by decide +kernel)) (Block.ok.part holds19_6 0 3512 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 3397 438) (Block.part data19_5 0 3419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3397 438 (by decide +kernel)) (Block.ok.part holds19_5 0 3419 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 3412 423) (Block.part data19_4 0 3397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3412 423 (by decide +kernel)) (Block.ok.part holds19_4 0 3397 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 3313 522) (Block.part data19_3 0 3412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3313 522 (by decide +kernel)) (Block.ok.part holds19_3 0 3412 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 3409 426) (Block.part data19_2 0 3313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3409 426 (by decide +kernel)) (Block.ok.part holds19_2 0 3313 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3531 304) (Block.part data19_1 0 3409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3531 304 (by decide +kernel)) (Block.ok.part holds19_1 0 3409 (by decide +kernel)))
