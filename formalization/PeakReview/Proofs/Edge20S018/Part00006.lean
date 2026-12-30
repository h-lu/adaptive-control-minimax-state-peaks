module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S018.Data

/-! Terminal root 20. The kernel checks every transition on 161,577 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S018
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds26_0 : Block.ok 20 data26_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds25_0 : Block.ok 20 data25_0 :=
  Block.pass (b := data26_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds26_0

theorem holds24_0 : Block.ok 20 data24_0 :=
  Block.pass (b := data25_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds25_0

theorem holds23_1 : Block.ok 20 data23_1 :=
  Block.pass (b := (Block.part data24_0 1306 1595)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 1306 1595 (by decide +kernel))

theorem holds23_0 : Block.ok 20 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 1306)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 1306 (by decide +kernel))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.part data23_1 981 1762)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 981 1762 (by decide +kernel))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 1695 1048) (Block.part data23_1 0 981))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 1695 1048 (by decide +kernel)) (Block.ok.part holds23_1 0 981 (by decide +kernel)))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 1695)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 1695 (by decide +kernel))

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.part data22_2 2125 811)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 2125 811 (by decide +kernel))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.part data22_2 617 1508)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 617 1508 (by decide +kernel))

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 1449 1486) (Block.part data22_2 0 617))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 1449 1486 (by decide +kernel)) (Block.ok.part holds22_2 0 617 (by decide +kernel)))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2095 840) (Block.part data22_1 0 1449))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2095 840 (by decide +kernel)) (Block.ok.part holds22_1 0 1449 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2095)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2095 (by decide +kernel))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.part data21_4 1223 2094)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_4 1223 2094 (by decide +kernel))

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_3 3309 7) (Block.part data21_4 0 1223))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3309 7 (by decide +kernel)) (Block.ok.part holds21_4 0 1223 (by decide +kernel)))

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.part data21_3 1816 1493)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 1816 1493 (by decide +kernel))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 2954 363) (Block.part data21_3 0 1816))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2954 363 (by decide +kernel)) (Block.ok.part holds21_3 0 1816 (by decide +kernel)))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.part data21_2 480 2474)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 480 2474 (by decide +kernel))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 1360 1956) (Block.part data21_2 0 480))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 1360 1956 (by decide +kernel)) (Block.ok.part holds21_2 0 480 (by decide +kernel)))

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2261 1055) (Block.part data21_1 0 1360))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2261 1055 (by decide +kernel)) (Block.ok.part holds21_1 0 1360 (by decide +kernel)))

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2261)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2261 (by decide +kernel))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.part data20_7 145 3412)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_7 145 3412 (by decide +kernel))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_6 1083 2473) (Block.part data20_7 0 145))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1083 2473 (by decide +kernel)) (Block.ok.part holds20_7 0 145 (by decide +kernel)))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_5 2400 1156) (Block.part data20_6 0 1083))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2400 1156 (by decide +kernel)) (Block.ok.part holds20_6 0 1083 (by decide +kernel)))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_4 3433 123) (Block.part data20_5 0 2400))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 3433 123 (by decide +kernel)) (Block.ok.part holds20_5 0 2400 (by decide +kernel)))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.part data20_4 618 2815)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_4 618 2815 (by decide +kernel))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 1052 2504) (Block.part data20_4 0 618))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1052 2504 (by decide +kernel)) (Block.ok.part holds20_4 0 618 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 1535 2021) (Block.part data20_3 0 1052))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1535 2021 (by decide +kernel)) (Block.ok.part holds20_3 0 1052 (by decide +kernel)))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 2114 1442) (Block.part data20_2 0 1535))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 2114 1442 (by decide +kernel)) (Block.ok.part holds20_2 0 1535 (by decide +kernel)))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2743 813) (Block.part data20_1 0 2114))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2743 813 (by decide +kernel)) (Block.ok.part holds20_1 0 2114 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2743)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2743 (by decide +kernel))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.part data19_9 245 3731)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_9 245 3731 (by decide +kernel))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_8 1027 2948) (Block.part data19_9 0 245))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 1027 2948 (by decide +kernel)) (Block.ok.part holds19_9 0 245 (by decide +kernel)))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_7 2046 1929) (Block.part data19_8 0 1027))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 2046 1929 (by decide +kernel)) (Block.ok.part holds19_8 0 1027 (by decide +kernel)))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_6 3162 814) (Block.part data19_7 0 2046))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3162 814 (by decide +kernel)) (Block.ok.part holds19_7 0 2046 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.part data19_6 214 2948)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_6 214 2948 (by decide +kernel))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_5 1123 2852) (Block.part data19_6 0 214))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1123 2852 (by decide +kernel)) (Block.ok.part holds19_6 0 214 (by decide +kernel)))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 1676 2299) (Block.part data19_5 0 1123))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1676 2299 (by decide +kernel)) (Block.ok.part holds19_5 0 1123 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 2053 1923) (Block.part data19_4 0 1676))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2053 1923 (by decide +kernel)) (Block.ok.part holds19_4 0 1676 (by decide +kernel)))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 2414 1561) (Block.part data19_3 0 2053))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2414 1561 (by decide +kernel)) (Block.ok.part holds19_3 0 2053 (by decide +kernel)))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 2987 988) (Block.part data19_2 0 2414))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 2987 988 (by decide +kernel)) (Block.ok.part holds19_2 0 2414 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3531 444) (Block.part data19_1 0 2987))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3531 444 (by decide +kernel)) (Block.ok.part holds19_1 0 2987 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3531)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3531 (by decide +kernel))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.part data18_11 21 3858)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_11 21 3858 (by decide +kernel))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_10 157 3722) (Block.part data18_11 0 21))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 157 3722 (by decide +kernel)) (Block.ok.part holds18_11 0 21 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_9 300 3579) (Block.part data18_10 0 157))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 300 3579 (by decide +kernel)) (Block.ok.part holds18_10 0 157 (by decide +kernel)))
