module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S067.Data

/-! Terminal root 16. The kernel checks every transition on 164,076 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S067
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

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := data26_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds26_0

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := data25_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds25_0

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.part data24_0 1788 2170)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 1788 2170 (by decide +kernel))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 1788)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 1788 (by decide +kernel))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.part data23_1 1759 2110)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 1759 2110 (by decide +kernel))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_0 3715 153) (Block.part data23_1 0 1759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3715 153 (by decide +kernel)) (Block.ok.part holds23_1 0 1759 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.part data23_0 1754 1961)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 1754 1961 (by decide +kernel))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 1754)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 1754 (by decide +kernel))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.part data22_3 1122 2259)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 1122 2259 (by decide +kernel))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 2155 1225) (Block.part data22_3 0 1122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2155 1225 (by decide +kernel)) (Block.ok.part holds22_3 0 1122 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 3023 357) (Block.part data22_2 0 2155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3023 357 (by decide +kernel)) (Block.ok.part holds22_2 0 2155 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 682 2341)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 682 2341 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2025 1355) (Block.part data22_1 0 682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2025 1355 (by decide +kernel)) (Block.ok.part holds22_1 0 682 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2025)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2025 (by decide +kernel))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.part data21_5 1239 2477)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 1239 2477 (by decide +kernel))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_4 2646 1069) (Block.part data21_5 0 1239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2646 1069 (by decide +kernel)) (Block.ok.part holds21_5 0 1239 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.part data21_4 171 2475)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_4 171 2475 (by decide +kernel))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 1202 2514) (Block.part data21_4 0 171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1202 2514 (by decide +kernel)) (Block.ok.part holds21_4 0 171 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 2267 1448) (Block.part data21_3 0 1202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2267 1448 (by decide +kernel)) (Block.ok.part holds21_3 0 1202 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_1 3304 412) (Block.part data21_2 0 2267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3304 412 (by decide +kernel)) (Block.ok.part holds21_2 0 2267 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.part data21_1 955 2349)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 955 2349 (by decide +kernel))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2412 1303) (Block.part data21_1 0 955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2412 1303 (by decide +kernel)) (Block.ok.part holds21_1 0 955 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2412)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2412 (by decide +kernel))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.part data20_8 1181 2757)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_8 1181 2757 (by decide +kernel))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_7 2261 1676) (Block.part data20_8 0 1181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2261 1676 (by decide +kernel)) (Block.ok.part holds20_8 0 1181 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_6 3387 550) (Block.part data20_7 0 2261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 3387 550 (by decide +kernel)) (Block.ok.part holds20_7 0 2261 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.part data20_6 618 2769)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_6 618 2769 (by decide +kernel))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_5 1826 2112) (Block.part data20_6 0 618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1826 2112 (by decide +kernel)) (Block.ok.part holds20_6 0 618 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_4 3092 845) (Block.part data20_5 0 1826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 3092 845 (by decide +kernel)) (Block.ok.part holds20_5 0 1826 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.part data20_4 454 2638)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_4 454 2638 (by decide +kernel))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_3 1640 2297) (Block.part data20_4 0 454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1640 2297 (by decide +kernel)) (Block.ok.part holds20_4 0 454 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 2824 1114) (Block.part data20_3 0 1640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2824 1114 (by decide +kernel)) (Block.ok.part holds20_3 0 1640 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.part data20_2 79 2745)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_2 79 2745 (by decide +kernel))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 1400 2537) (Block.part data20_2 0 79))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1400 2537 (by decide +kernel)) (Block.ok.part holds20_2 0 79 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2597 1340) (Block.part data20_1 0 1400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2597 1340 (by decide +kernel)) (Block.ok.part holds20_1 0 1400 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2597)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2597 (by decide +kernel))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_11 3900 57) data19_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 3900 57 (by decide +kernel)) holds19_12)

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_10 3876 82) (Block.part data19_11 0 3900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 3876 82 (by decide +kernel)) (Block.ok.part holds19_11 0 3900 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.part data19_10 118 3758)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_10 118 3758 (by decide +kernel))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_9 362 3595) (Block.part data19_10 0 118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 362 3595 (by decide +kernel)) (Block.ok.part holds19_10 0 118 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_8 639 3319) (Block.part data19_9 0 362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 639 3319 (by decide +kernel)) (Block.ok.part holds19_9 0 362 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_7 1100 2857) (Block.part data19_8 0 639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 1100 2857 (by decide +kernel)) (Block.ok.part holds19_8 0 639 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_6 1634 2324) (Block.part data19_7 0 1100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 1634 2324 (by decide +kernel)) (Block.ok.part holds19_7 0 1100 (by decide +kernel)))
