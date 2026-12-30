module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S075S002.Data

/-! Terminal root 16. The kernel checks every transition on 161,068 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_0 1769 602)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1769 602 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_0 1063 706)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1063 706 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 358 705)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 358 705 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 358)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 358 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.part data4_3 953 2250)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 953 2250 (by decide +kernel))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_2 2229 974) (Block.part data4_3 0 953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2229 974 (by decide +kernel)) (Block.ok.part holds4_3 0 953 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_2 562 1667)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 562 1667 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_1 2400 803) (Block.part data4_2 0 562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2400 803 (by decide +kernel)) (Block.ok.part holds4_2 0 562 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_1 1093 1307)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1093 1307 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_0 2945 257) (Block.part data4_1 0 1093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2945 257 (by decide +kernel)) (Block.ok.part holds4_1 0 1093 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 1446 1499)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1446 1499 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1446)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1446 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.part data3_7 593 3085)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_7 593 3085 (by decide +kernel))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_6 921 2756) (Block.part data3_7 0 593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 921 2756 (by decide +kernel)) (Block.ok.part holds3_7 0 593 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_5 1161 2517) (Block.part data3_6 0 921))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1161 2517 (by decide +kernel)) (Block.ok.part holds3_6 0 921 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_4 1715 1962) (Block.part data3_5 0 1161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1715 1962 (by decide +kernel)) (Block.ok.part holds3_5 0 1161 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_3 2568 1110) (Block.part data3_4 0 1715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2568 1110 (by decide +kernel)) (Block.ok.part holds3_4 0 1715 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_2 3485 192) (Block.part data3_3 0 2568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 3485 192 (by decide +kernel)) (Block.ok.part holds3_3 0 2568 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.part data3_2 867 2618)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 867 2618 (by decide +kernel))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 1843 1835) (Block.part data3_2 0 867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1843 1835 (by decide +kernel)) (Block.ok.part holds3_2 0 867 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2773 904) (Block.part data3_1 0 1843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2773 904 (by decide +kernel)) (Block.ok.part holds3_1 0 1843 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2773)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2773 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.part data2_9 466 3557)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_9 466 3557 (by decide +kernel))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_8 779 3243) (Block.part data2_9 0 466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 779 3243 (by decide +kernel)) (Block.ok.part holds2_9 0 466 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_7 1198 2825) (Block.part data2_8 0 779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1198 2825 (by decide +kernel)) (Block.ok.part holds2_8 0 779 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_6 1529 2493) (Block.part data2_7 0 1198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1529 2493 (by decide +kernel)) (Block.ok.part holds2_7 0 1198 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_5 1956 2066) (Block.part data2_6 0 1529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1956 2066 (by decide +kernel)) (Block.ok.part holds2_6 0 1529 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_4 2590 1433) (Block.part data2_5 0 1956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2590 1433 (by decide +kernel)) (Block.ok.part holds2_5 0 1956 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_3 3505 517) (Block.part data2_4 0 2590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3505 517 (by decide +kernel)) (Block.ok.part holds2_4 0 2590 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_3 673 2832)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 673 2832 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 1746 2277) (Block.part data2_3 0 673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1746 2277 (by decide +kernel)) (Block.ok.part holds2_3 0 673 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2622 1400) (Block.part data2_2 0 1746))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2622 1400 (by decide +kernel)) (Block.ok.part holds2_2 0 1746 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3332 690) (Block.part data2_1 0 2622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3332 690 (by decide +kernel)) (Block.ok.part holds2_1 0 2622 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3332)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3332 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_10 3656 188) data1_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 3656 188 (by decide +kernel)) holds1_11)

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 3485 358) (Block.part data1_10 0 3656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 3485 358 (by decide +kernel)) (Block.ok.part holds1_10 0 3656 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 3282 562) (Block.part data1_9 0 3485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 3282 562 (by decide +kernel)) (Block.ok.part holds1_9 0 3485 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 3062 782) (Block.part data1_8 0 3282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 3062 782 (by decide +kernel)) (Block.ok.part holds1_8 0 3282 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 2964 879) (Block.part data1_7 0 3062))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2964 879 (by decide +kernel)) (Block.ok.part holds1_7 0 3062 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 2858 986) (Block.part data1_6 0 2964))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 2858 986 (by decide +kernel)) (Block.ok.part holds1_6 0 2964 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 2924 920) (Block.part data1_5 0 2858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2924 920 (by decide +kernel)) (Block.ok.part holds1_5 0 2858 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 3038 805) (Block.part data1_4 0 2924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3038 805 (by decide +kernel)) (Block.ok.part holds1_4 0 2924 (by decide +kernel)))
