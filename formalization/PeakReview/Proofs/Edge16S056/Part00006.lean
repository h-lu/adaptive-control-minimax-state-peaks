module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S056.Data

/-! Terminal root 16. The kernel checks every transition on 160,391 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S056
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
  Block.pass (b := (Block.part data25_0 1520 1655)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 1520 1655 (by decide +kernel))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1520)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1520 (by decide +kernel))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.part data24_1 92 1947)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 92 1947 (by decide +kernel))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 92))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 92 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2459 124) data23_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2459 124 (by decide +kernel)) holds23_1)

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2459)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2459 (by decide +kernel))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 761 2879)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 761 2879 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 1987 1653) (Block.part data22_1 0 761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 1987 1653 (by decide +kernel)) (Block.ok.part holds22_1 0 761 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 1987)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 1987 (by decide +kernel))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.part data21_2 1406 2422)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 1406 2422 (by decide +kernel))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_1 2768 1059) (Block.part data21_2 0 1406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2768 1059 (by decide +kernel)) (Block.ok.part holds21_2 0 1406 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.part data21_1 512 2256)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 512 2256 (by decide +kernel))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2103 1724) (Block.part data21_1 0 512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2103 1724 (by decide +kernel)) (Block.ok.part holds21_1 0 512 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2103)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2103 (by decide +kernel))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.part data20_4 1195 2314)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_4 1195 2314 (by decide +kernel))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_3 2368 1141) (Block.part data20_4 0 1195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2368 1141 (by decide +kernel)) (Block.ok.part holds20_4 0 1195 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.part data20_3 194 2174)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_3 194 2174 (by decide +kernel))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 1702 1806) (Block.part data20_3 0 194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1702 1806 (by decide +kernel)) (Block.ok.part holds20_3 0 194 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_1 3006 503) (Block.part data20_2 0 1702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3006 503 (by decide +kernel)) (Block.ok.part holds20_2 0 1702 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.part data20_1 817 2189)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_1 817 2189 (by decide +kernel))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2280 1228) (Block.part data20_1 0 817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2280 1228 (by decide +kernel)) (Block.ok.part holds20_1 0 817 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2280)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2280 (by decide +kernel))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.part data19_7 30 3780)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_7 30 3780 (by decide +kernel))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_6 451 3359) (Block.part data19_7 0 30))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 451 3359 (by decide +kernel)) (Block.ok.part holds19_7 0 30 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_5 1044 2765) (Block.part data19_6 0 451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1044 2765 (by decide +kernel)) (Block.ok.part holds19_6 0 451 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_4 1617 2193) (Block.part data19_5 0 1044))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1617 2193 (by decide +kernel)) (Block.ok.part holds19_5 0 1044 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_3 2241 1569) (Block.part data19_4 0 1617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2241 1569 (by decide +kernel)) (Block.ok.part holds19_4 0 1617 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_2 3165 644) (Block.part data19_3 0 2241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3165 644 (by decide +kernel)) (Block.ok.part holds19_3 0 2241 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.part data19_2 294 2871)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_2 294 2871 (by decide +kernel))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 1434 2376) (Block.part data19_2 0 294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1434 2376 (by decide +kernel)) (Block.ok.part holds19_2 0 294 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2524 1285) (Block.part data19_1 0 1434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2524 1285 (by decide +kernel)) (Block.ok.part holds19_1 0 1434 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2524)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2524 (by decide +kernel))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_8 3998 12) data18_9)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 3998 12 (by decide +kernel)) holds18_9)

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.part data18_8 124 3874)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_8 124 3874 (by decide +kernel))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_7 389 3621) (Block.part data18_8 0 124))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 389 3621 (by decide +kernel)) (Block.ok.part holds18_8 0 124 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 537 3473) (Block.part data18_7 0 389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 537 3473 (by decide +kernel)) (Block.ok.part holds18_7 0 389 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 791 3219) (Block.part data18_6 0 537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 791 3219 (by decide +kernel)) (Block.ok.part holds18_6 0 537 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 983 3027) (Block.part data18_5 0 791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 983 3027 (by decide +kernel)) (Block.ok.part holds18_5 0 791 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 1303 2707) (Block.part data18_4 0 983))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 1303 2707 (by decide +kernel)) (Block.ok.part holds18_4 0 983 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 1722 2288) (Block.part data18_3 0 1303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1722 2288 (by decide +kernel)) (Block.ok.part holds18_3 0 1303 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 2366 1644) (Block.part data18_2 0 1722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 2366 1644 (by decide +kernel)) (Block.ok.part holds18_2 0 1722 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 2973 1036) (Block.part data18_1 0 2366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 2973 1036 (by decide +kernel)) (Block.ok.part holds18_1 0 2366 (by decide +kernel)))
