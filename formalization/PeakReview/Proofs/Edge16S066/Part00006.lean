module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S066.Data

/-! Terminal root 16. The kernel checks every transition on 159,126 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S066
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

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := data24_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds24_0

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := data23_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds23_0

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.part data22_0 1185 1663)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 1185 1663 (by decide +kernel))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 1185)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 1185 (by decide +kernel))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.part data21_1 2171 1342)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 2171 1342 (by decide +kernel))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.part data21_1 850 1321)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 850 1321 (by decide +kernel))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_0 2898 615) (Block.part data21_1 0 850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2898 615 (by decide +kernel)) (Block.ok.part holds21_1 0 850 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.part data21_0 1346 1552)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 1346 1552 (by decide +kernel))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 1346)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 1346 (by decide +kernel))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.part data20_4 1077 2245)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_4 1077 2245 (by decide +kernel))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_3 2138 1183) (Block.part data20_4 0 1077))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2138 1183 (by decide +kernel)) (Block.ok.part holds20_4 0 1077 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 3201 120) (Block.part data20_3 0 2138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 3201 120 (by decide +kernel)) (Block.ok.part holds20_3 0 2138 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.part data20_2 1023 2178)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_2 1023 2178 (by decide +kernel))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 1905 1416) (Block.part data20_2 0 1023))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1905 1416 (by decide +kernel)) (Block.ok.part holds20_2 0 1023 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2573 748) (Block.part data20_1 0 1905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2573 748 (by decide +kernel)) (Block.ok.part holds20_1 0 1905 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2573)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2573 (by decide +kernel))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.part data19_6 936 2882)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_6 936 2882 (by decide +kernel))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_5 1825 1992) (Block.part data19_6 0 936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1825 1992 (by decide +kernel)) (Block.ok.part holds19_6 0 936 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_4 2549 1269) (Block.part data19_5 0 1825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 2549 1269 (by decide +kernel)) (Block.ok.part holds19_5 0 1825 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_3 3394 423) (Block.part data19_4 0 2549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3394 423 (by decide +kernel)) (Block.ok.part holds19_4 0 2549 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.part data19_3 428 2966)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_3 428 2966 (by decide +kernel))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 1274 2544) (Block.part data19_3 0 428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1274 2544 (by decide +kernel)) (Block.ok.part holds19_3 0 428 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 1961 1856) (Block.part data19_2 0 1274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1961 1856 (by decide +kernel)) (Block.ok.part holds19_2 0 1274 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2773 1044) (Block.part data19_1 0 1961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2773 1044 (by decide +kernel)) (Block.ok.part holds19_1 0 1961 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2773)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2773 (by decide +kernel))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.part data18_8 304 3504)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_8 304 3504 (by decide +kernel))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_7 690 3118) (Block.part data18_8 0 304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 690 3118 (by decide +kernel)) (Block.ok.part holds18_8 0 304 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 1020 2787) (Block.part data18_7 0 690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1020 2787 (by decide +kernel)) (Block.ok.part holds18_7 0 690 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 1265 2543) (Block.part data18_6 0 1020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 1265 2543 (by decide +kernel)) (Block.ok.part holds18_6 0 1020 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 1427 2381) (Block.part data18_5 0 1265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 1427 2381 (by decide +kernel)) (Block.ok.part holds18_5 0 1265 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 1603 2204) (Block.part data18_4 0 1427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 1603 2204 (by decide +kernel)) (Block.ok.part holds18_4 0 1427 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 1865 1943) (Block.part data18_3 0 1603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1865 1943 (by decide +kernel)) (Block.ok.part holds18_3 0 1603 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 2303 1505) (Block.part data18_2 0 1865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 2303 1505 (by decide +kernel)) (Block.ok.part holds18_2 0 1865 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 2894 913) (Block.part data18_1 0 2303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 2894 913 (by decide +kernel)) (Block.ok.part holds18_1 0 2303 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 2894)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 2894 (by decide +kernel))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_8 3106 546) data17_9)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 3106 546 (by decide +kernel)) holds17_9)

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 2528 1124) (Block.part data17_8 0 3106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 2528 1124 (by decide +kernel)) (Block.ok.part holds17_8 0 3106 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 1914 1737) (Block.part data17_7 0 2528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1914 1737 (by decide +kernel)) (Block.ok.part holds17_7 0 2528 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 1403 2249) (Block.part data17_6 0 1914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 1403 2249 (by decide +kernel)) (Block.ok.part holds17_6 0 1914 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 894 2758) (Block.part data17_5 0 1403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 894 2758 (by decide +kernel)) (Block.ok.part holds17_5 0 1403 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 444 3207) (Block.part data17_4 0 894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 444 3207 (by decide +kernel)) (Block.ok.part holds17_4 0 894 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 164 3488) (Block.part data17_3 0 444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 164 3488 (by decide +kernel)) (Block.ok.part holds17_3 0 444 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 61 3591) (Block.part data17_2 0 164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 61 3591 (by decide +kernel)) (Block.ok.part holds17_2 0 164 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 61))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 61 (by decide +kernel)))
