module

public import PeakReview.Proofs.Edge20S003.Part00006

/-! Terminal root 20. The kernel checks every transition on 167,655 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_10 : Block.ok 20 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_7 2385 1375) (Block.part data22_8 0 1805))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2385 1375 (by decide +kernel)) (Block.ok.part holds22_8 0 1805 (by decide +kernel)))

theorem holds21_9 : Block.ok 20 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_6 3336 424) (Block.part data22_7 0 2385))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 3336 424 (by decide +kernel)) (Block.ok.part holds22_7 0 2385 (by decide +kernel)))

theorem holds21_8 : Block.ok 20 data21_8 :=
  Block.pass (b := (Block.part data22_6 714 2622)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_6 714 2622 (by decide +kernel))

theorem holds21_7 : Block.ok 20 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_5 1635 2125) (Block.part data22_6 0 714))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1635 2125 (by decide +kernel)) (Block.ok.part holds22_6 0 714 (by decide +kernel)))

theorem holds21_6 : Block.ok 20 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_4 2411 1349) (Block.part data22_5 0 1635))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2411 1349 (by decide +kernel)) (Block.ok.part holds22_5 0 1635 (by decide +kernel)))

theorem holds21_5 : Block.ok 20 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 3153 607) (Block.part data22_4 0 2411))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3153 607 (by decide +kernel)) (Block.ok.part holds22_4 0 2411 (by decide +kernel)))

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 3629 131) (Block.part data22_3 0 3153))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3629 131 (by decide +kernel)) (Block.ok.part holds22_3 0 3153 (by decide +kernel)))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.part data22_2 241 3388)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 241 3388 (by decide +kernel))

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 960 2800) (Block.part data22_2 0 241))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 960 2800 (by decide +kernel)) (Block.ok.part holds22_2 0 241 (by decide +kernel)))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2034 1726) (Block.part data22_1 0 960))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2034 1726 (by decide +kernel)) (Block.ok.part holds22_1 0 960 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2034)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2034 (by decide +kernel))

theorem holds20_20 : Block.ok 20 data20_20 :=
  Block.pass (b := (Block.part data21_16 16 3970)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_16 16 3970 (by decide +kernel))

theorem holds20_19 : Block.ok 20 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_15 497 3489) (Block.part data21_16 0 16))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 497 3489 (by decide +kernel)) (Block.ok.part holds21_16 0 16 (by decide +kernel)))

theorem holds20_18 : Block.ok 20 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_14 956 3030) (Block.part data21_15 0 497))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 956 3030 (by decide +kernel)) (Block.ok.part holds21_15 0 497 (by decide +kernel)))

theorem holds20_17 : Block.ok 20 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_13 1327 2658) (Block.part data21_14 0 956))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 1327 2658 (by decide +kernel)) (Block.ok.part holds21_14 0 956 (by decide +kernel)))

theorem holds20_16 : Block.ok 20 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_12 1775 2211) (Block.part data21_13 0 1327))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 1775 2211 (by decide +kernel)) (Block.ok.part holds21_13 0 1327 (by decide +kernel)))

theorem holds20_15 : Block.ok 20 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_11 2141 1845) (Block.part data21_12 0 1775))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2141 1845 (by decide +kernel)) (Block.ok.part holds21_12 0 1775 (by decide +kernel)))

theorem holds20_14 : Block.ok 20 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_10 2460 1525) (Block.part data21_11 0 2141))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2460 1525 (by decide +kernel)) (Block.ok.part holds21_11 0 2141 (by decide +kernel)))

theorem holds20_13 : Block.ok 20 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_9 3087 899) (Block.part data21_10 0 2460))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3087 899 (by decide +kernel)) (Block.ok.part holds21_10 0 2460 (by decide +kernel)))

theorem holds20_12 : Block.ok 20 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_8 3819 167) (Block.part data21_9 0 3087))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3819 167 (by decide +kernel)) (Block.ok.part holds21_9 0 3087 (by decide +kernel)))

theorem holds20_11 : Block.ok 20 data20_11 :=
  Block.pass (b := (Block.part data21_8 783 3036)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 783 3036 (by decide +kernel))

theorem holds20_10 : Block.ok 20 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_7 1807 2179) (Block.part data21_8 0 783))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1807 2179 (by decide +kernel)) (Block.ok.part holds21_8 0 783 (by decide +kernel)))

theorem holds20_9 : Block.ok 20 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_6 2576 1409) (Block.part data21_7 0 1807))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2576 1409 (by decide +kernel)) (Block.ok.part holds21_7 0 1807 (by decide +kernel)))

theorem holds20_8 : Block.ok 20 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_5 3113 873) (Block.part data21_6 0 2576))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3113 873 (by decide +kernel)) (Block.ok.part holds21_6 0 2576 (by decide +kernel)))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_4 3715 271) (Block.part data21_5 0 3113))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3715 271 (by decide +kernel)) (Block.ok.part holds21_5 0 3113 (by decide +kernel)))

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.part data21_4 502 3213)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_4 502 3213 (by decide +kernel))

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 1105 2880) (Block.part data21_4 0 502))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1105 2880 (by decide +kernel)) (Block.ok.part holds21_4 0 502 (by decide +kernel)))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 2032 1954) (Block.part data21_3 0 1105))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2032 1954 (by decide +kernel)) (Block.ok.part holds21_3 0 1105 (by decide +kernel)))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_1 3204 782) (Block.part data21_2 0 2032))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3204 782 (by decide +kernel)) (Block.ok.part holds21_2 0 2032 (by decide +kernel)))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.part data21_1 645 2559)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 645 2559 (by decide +kernel))

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2240 1745) (Block.part data21_1 0 645))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2240 1745 (by decide +kernel)) (Block.ok.part holds21_1 0 645 (by decide +kernel)))

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2240)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2240 (by decide +kernel))

theorem holds19_24 : Block.ok 20 data19_24 :=
  Block.pass (b := (Block.part data20_20 82 3896)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_20 82 3896 (by decide +kernel))

theorem holds19_23 : Block.ok 20 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_19 458 3519) (Block.part data20_20 0 82))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 458 3519 (by decide +kernel)) (Block.ok.part holds20_20 0 82 (by decide +kernel)))

theorem holds19_22 : Block.ok 20 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_18 972 3006) (Block.part data20_19 0 458))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 972 3006 (by decide +kernel)) (Block.ok.part holds20_19 0 458 (by decide +kernel)))

theorem holds19_21 : Block.ok 20 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_17 1234 2743) (Block.part data20_18 0 972))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 1234 2743 (by decide +kernel)) (Block.ok.part holds20_18 0 972 (by decide +kernel)))

theorem holds19_20 : Block.ok 20 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_16 1444 2533) (Block.part data20_17 0 1234))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 1444 2533 (by decide +kernel)) (Block.ok.part holds20_17 0 1234 (by decide +kernel)))

theorem holds19_19 : Block.ok 20 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_15 1705 2273) (Block.part data20_16 0 1444))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 1705 2273 (by decide +kernel)) (Block.ok.part holds20_16 0 1444 (by decide +kernel)))

theorem holds19_18 : Block.ok 20 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_14 1947 2030) (Block.part data20_15 0 1705))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 1947 2030 (by decide +kernel)) (Block.ok.part holds20_15 0 1705 (by decide +kernel)))

theorem holds19_17 : Block.ok 20 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_13 2558 1420) (Block.part data20_14 0 1947))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2558 1420 (by decide +kernel)) (Block.ok.part holds20_14 0 1947 (by decide +kernel)))

theorem holds19_16 : Block.ok 20 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_12 3194 783) (Block.part data20_13 0 2558))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 3194 783 (by decide +kernel)) (Block.ok.part holds20_13 0 2558 (by decide +kernel)))

theorem holds19_15 : Block.ok 20 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_11 3858 119) (Block.part data20_12 0 3194))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 3858 119 (by decide +kernel)) (Block.ok.part holds20_12 0 3194 (by decide +kernel)))
