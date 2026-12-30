module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S051S000.Data

/-! Terminal root 16. The kernel checks every transition on 166,784 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 542 459)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 542 459 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 542)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 542 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 862 1156)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 862 1156 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 1147 870) (Block.part data6_1 0 862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 1147 870 (by decide +kernel)) (Block.ok.part holds6_1 0 862 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1147)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1147 (by decide +kernel))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.part data5_2 2656 1320)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 2656 1320 (by decide +kernel))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.part data5_2 1075 1581)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 1075 1581 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_1 3387 589) (Block.part data5_2 0 1075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3387 589 (by decide +kernel)) (Block.ok.part holds5_2 0 1075 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_1 1412 1975)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1412 1975 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_0 3463 513) (Block.part data5_1 0 1412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3463 513 (by decide +kernel)) (Block.ok.part holds5_1 0 1412 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_0 1964 1499)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1964 1499 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 809 1155)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 809 1155 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 809)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 809 (by decide +kernel))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.part data4_7 1327 2400)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_7 1327 2400 (by decide +kernel))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_6 2562 1165) (Block.part data4_7 0 1327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 2562 1165 (by decide +kernel)) (Block.ok.part holds4_7 0 1327 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_5 3714 13) (Block.part data4_6 0 2562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3714 13 (by decide +kernel)) (Block.ok.part holds4_6 0 2562 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.part data4_5 1006 2708)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_5 1006 2708 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_4 1902 1825) (Block.part data4_5 0 1006))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 1902 1825 (by decide +kernel)) (Block.ok.part holds4_5 0 1006 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_3 2849 878) (Block.part data4_4 0 1902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2849 878 (by decide +kernel)) (Block.ok.part holds4_4 0 1902 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_3 228 2621)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 228 2621 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_2 1489 2238) (Block.part data4_3 0 228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1489 2238 (by decide +kernel)) (Block.ok.part holds4_3 0 228 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_1 2838 889) (Block.part data4_2 0 1489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2838 889 (by decide +kernel)) (Block.ok.part holds4_2 0 1489 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_1 404 2434)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 404 2434 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 1941 1786) (Block.part data4_1 0 404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 1941 1786 (by decide +kernel)) (Block.ok.part holds4_1 0 404 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1941)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1941 (by decide +kernel))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.part data3_11 407 3588)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_11 407 3588 (by decide +kernel))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_10 615 3379) (Block.part data3_11 0 407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 615 3379 (by decide +kernel)) (Block.ok.part holds3_11 0 407 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_9 968 3027) (Block.part data3_10 0 615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 968 3027 (by decide +kernel)) (Block.ok.part holds3_10 0 615 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_8 1290 2704) (Block.part data3_9 0 968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 1290 2704 (by decide +kernel)) (Block.ok.part holds3_9 0 968 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_7 1407 2588) (Block.part data3_8 0 1290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 1407 2588 (by decide +kernel)) (Block.ok.part holds3_8 0 1290 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 1434 2560) (Block.part data3_7 0 1407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 1434 2560 (by decide +kernel)) (Block.ok.part holds3_7 0 1407 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 1742 2252) (Block.part data3_6 0 1434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1742 2252 (by decide +kernel)) (Block.ok.part holds3_6 0 1434 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 2130 1865) (Block.part data3_5 0 1742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2130 1865 (by decide +kernel)) (Block.ok.part holds3_5 0 1742 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 2413 1581) (Block.part data3_4 0 2130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2413 1581 (by decide +kernel)) (Block.ok.part holds3_4 0 2130 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 2767 1228) (Block.part data3_3 0 2413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2767 1228 (by decide +kernel)) (Block.ok.part holds3_3 0 2413 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 3115 879) (Block.part data3_2 0 2767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3115 879 (by decide +kernel)) (Block.ok.part holds3_2 0 2767 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3480 514) (Block.part data3_1 0 3115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3480 514 (by decide +kernel)) (Block.ok.part holds3_1 0 3115 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3480)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3480 (by decide +kernel))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.part data2_12 144 3843)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_12 144 3843 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_11 442 3544) (Block.part data2_12 0 144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 442 3544 (by decide +kernel)) (Block.ok.part holds2_12 0 144 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_10 630 3356) (Block.part data2_11 0 442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 630 3356 (by decide +kernel)) (Block.ok.part holds2_11 0 442 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_9 758 3229) (Block.part data2_10 0 630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 758 3229 (by decide +kernel)) (Block.ok.part holds2_10 0 630 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 858 3128) (Block.part data2_9 0 758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 858 3128 (by decide +kernel)) (Block.ok.part holds2_9 0 758 (by decide +kernel)))
