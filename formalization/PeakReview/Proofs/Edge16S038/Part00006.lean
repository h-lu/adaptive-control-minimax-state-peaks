module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S038.Data

/-! Terminal root 16. The kernel checks every transition on 157,531 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S038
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

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.part data25_0 1581 1670)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 1581 1670 (by decide +kernel))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1581)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1581 (by decide +kernel))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.part data24_1 1051 2154)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 1051 2154 (by decide +kernel))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 1983 1222) (Block.part data24_1 0 1051))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 1983 1222 (by decide +kernel)) (Block.ok.part holds24_1 0 1051 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 1983)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 1983 (by decide +kernel))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.part data23_2 1268 2177)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 1268 2177 (by decide +kernel))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 1880 1564) (Block.part data23_2 0 1268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1880 1564 (by decide +kernel)) (Block.ok.part holds23_2 0 1268 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2522 922) (Block.part data23_1 0 1880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2522 922 (by decide +kernel)) (Block.ok.part holds23_1 0 1880 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2522)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2522 (by decide +kernel))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.part data22_3 2147 1795)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 2147 1795 (by decide +kernel))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.part data22_3 107 2040)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 107 2040 (by decide +kernel))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 1743 2198) (Block.part data22_3 0 107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 1743 2198 (by decide +kernel)) (Block.ok.part holds22_3 0 107 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 3303 639) (Block.part data22_2 0 1743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3303 639 (by decide +kernel)) (Block.ok.part holds22_2 0 1743 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 839 2464)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 839 2464 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2233 1708) (Block.part data22_1 0 839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2233 1708 (by decide +kernel)) (Block.ok.part holds22_1 0 839 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2233)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2233 (by decide +kernel))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.part data21_6 1468 2012)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_6 1468 2012 (by decide +kernel))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_5 2570 909) (Block.part data21_6 0 1468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2570 909 (by decide +kernel)) (Block.ok.part holds21_6 0 1468 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.part data21_5 4 2566)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 4 2566 (by decide +kernel))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 712 2768) (Block.part data21_5 0 4))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 712 2768 (by decide +kernel)) (Block.ok.part holds21_5 0 4 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 1277 2202) (Block.part data21_4 0 712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1277 2202 (by decide +kernel)) (Block.ok.part holds21_4 0 712 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 1756 1724) (Block.part data21_3 0 1277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1756 1724 (by decide +kernel)) (Block.ok.part holds21_3 0 1277 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2257 1222) (Block.part data21_2 0 1756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2257 1222 (by decide +kernel)) (Block.ok.part holds21_2 0 1756 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2808 671) (Block.part data21_1 0 2257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2808 671 (by decide +kernel)) (Block.ok.part holds21_1 0 2257 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2808)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2808 (by decide +kernel))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.part data20_8 292 3461)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_8 292 3461 (by decide +kernel))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_7 915 2838) (Block.part data20_8 0 292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 915 2838 (by decide +kernel)) (Block.ok.part holds20_8 0 292 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_6 1656 2097) (Block.part data20_7 0 915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1656 2097 (by decide +kernel)) (Block.ok.part holds20_7 0 915 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_5 2472 1281) (Block.part data20_6 0 1656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2472 1281 (by decide +kernel)) (Block.ok.part holds20_6 0 1656 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_4 3302 450) (Block.part data20_5 0 2472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 3302 450 (by decide +kernel)) (Block.ok.part holds20_5 0 2472 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.part data20_4 274 3028)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_4 274 3028 (by decide +kernel))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 1000 2753) (Block.part data20_4 0 274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1000 2753 (by decide +kernel)) (Block.ok.part holds20_4 0 274 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 1643 2110) (Block.part data20_3 0 1000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1643 2110 (by decide +kernel)) (Block.ok.part holds20_3 0 1000 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 2243 1510) (Block.part data20_2 0 1643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 2243 1510 (by decide +kernel)) (Block.ok.part holds20_2 0 1643 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2983 769) (Block.part data20_1 0 2243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2983 769 (by decide +kernel)) (Block.ok.part holds20_1 0 2243 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2983)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2983 (by decide +kernel))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.part data19_10 264 3695)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_10 264 3695 (by decide +kernel))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_9 836 3123) (Block.part data19_10 0 264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 836 3123 (by decide +kernel)) (Block.ok.part holds19_10 0 264 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_8 1487 2471) (Block.part data19_9 0 836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 1487 2471 (by decide +kernel)) (Block.ok.part holds19_9 0 836 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_7 2235 1724) (Block.part data19_8 0 1487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 2235 1724 (by decide +kernel)) (Block.ok.part holds19_8 0 1487 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_6 3050 908) (Block.part data19_7 0 2235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3050 908 (by decide +kernel)) (Block.ok.part holds19_7 0 2235 (by decide +kernel)))
