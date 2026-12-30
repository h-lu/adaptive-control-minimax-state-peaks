module

public import PeakReview.Proofs.Edge16S046.Part00013

/-! Terminal root 16. The kernel checks every transition on 164,917 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S046
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.part data21_2 127 3098)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 127 3098 (by decide +kernel))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 1224 2766) (Block.part data21_2 0 127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 1224 2766 (by decide +kernel)) (Block.ok.part holds21_2 0 127 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2615 1374) (Block.part data21_1 0 1224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2615 1374 (by decide +kernel)) (Block.ok.part holds21_1 0 1224 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2615)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2615 (by decide +kernel))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.part data20_26 54 3830)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_26 54 3830 (by decide +kernel))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_25 199 3685) (Block.part data20_26 0 54))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 199 3685 (by decide +kernel)) (Block.ok.part holds20_26 0 54 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_24 253 3631) (Block.part data20_25 0 199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 253 3631 (by decide +kernel)) (Block.ok.part holds20_25 0 199 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_23 346 3538) (Block.part data20_24 0 253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 346 3538 (by decide +kernel)) (Block.ok.part holds20_24 0 253 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_22 466 3417) (Block.part data20_23 0 346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 466 3417 (by decide +kernel)) (Block.ok.part holds20_23 0 346 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_21 665 3219) (Block.part data20_22 0 466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 665 3219 (by decide +kernel)) (Block.ok.part holds20_22 0 466 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_20 804 3080) (Block.part data20_21 0 665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 804 3080 (by decide +kernel)) (Block.ok.part holds20_21 0 665 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_19 1088 2796) (Block.part data20_20 0 804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 1088 2796 (by decide +kernel)) (Block.ok.part holds20_20 0 804 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_18 1368 2515) (Block.part data20_19 0 1088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 1368 2515 (by decide +kernel)) (Block.ok.part holds20_19 0 1088 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_17 1641 2243) (Block.part data20_18 0 1368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 1641 2243 (by decide +kernel)) (Block.ok.part holds20_18 0 1368 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_16 1805 2079) (Block.part data20_17 0 1641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 1805 2079 (by decide +kernel)) (Block.ok.part holds20_17 0 1641 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_15 1812 2072) (Block.part data20_16 0 1805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 1812 2072 (by decide +kernel)) (Block.ok.part holds20_16 0 1805 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_14 1857 2027) (Block.part data20_15 0 1812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 1857 2027 (by decide +kernel)) (Block.ok.part holds20_15 0 1812 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_13 1874 2009) (Block.part data20_14 0 1857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 1874 2009 (by decide +kernel)) (Block.ok.part holds20_14 0 1857 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_12 1905 1979) (Block.part data20_13 0 1874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 1905 1979 (by decide +kernel)) (Block.ok.part holds20_13 0 1874 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_11 2267 1617) (Block.part data20_12 0 1905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 2267 1617 (by decide +kernel)) (Block.ok.part holds20_12 0 1905 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_10 2448 1436) (Block.part data20_11 0 2267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 2448 1436 (by decide +kernel)) (Block.ok.part holds20_11 0 2267 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_9 2417 1466) (Block.part data20_10 0 2448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 2417 1466 (by decide +kernel)) (Block.ok.part holds20_10 0 2448 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_8 2436 1448) (Block.part data20_9 0 2417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2436 1448 (by decide +kernel)) (Block.ok.part holds20_9 0 2417 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_7 2400 1484) (Block.part data20_8 0 2436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2400 1484 (by decide +kernel)) (Block.ok.part holds20_8 0 2436 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 2321 1563) (Block.part data20_7 0 2400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 2321 1563 (by decide +kernel)) (Block.ok.part holds20_7 0 2400 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 2434 1450) (Block.part data20_6 0 2321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2434 1450 (by decide +kernel)) (Block.ok.part holds20_6 0 2321 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 2569 1314) (Block.part data20_5 0 2434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 2569 1314 (by decide +kernel)) (Block.ok.part holds20_5 0 2434 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 2548 1336) (Block.part data20_4 0 2569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2548 1336 (by decide +kernel)) (Block.ok.part holds20_4 0 2569 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 2628 1256) (Block.part data20_3 0 2548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2628 1256 (by decide +kernel)) (Block.ok.part holds20_3 0 2548 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 2885 999) (Block.part data20_2 0 2628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 2885 999 (by decide +kernel)) (Block.ok.part holds20_2 0 2628 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3347 536) (Block.part data20_1 0 2885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3347 536 (by decide +kernel)) (Block.ok.part holds20_1 0 2885 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3347)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3347 (by decide +kernel))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_26 3751 178) data19_27)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 3751 178 (by decide +kernel)) holds19_27)

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_25 3620 309) (Block.part data19_26 0 3751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 3620 309 (by decide +kernel)) (Block.ok.part holds19_26 0 3751 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_24 3412 518) (Block.part data19_25 0 3620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 3412 518 (by decide +kernel)) (Block.ok.part holds19_25 0 3620 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_23 3281 648) (Block.part data19_24 0 3412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 3281 648 (by decide +kernel)) (Block.ok.part holds19_24 0 3412 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_22 3087 842) (Block.part data19_23 0 3281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 3087 842 (by decide +kernel)) (Block.ok.part holds19_23 0 3281 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_21 2977 952) (Block.part data19_22 0 3087))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 2977 952 (by decide +kernel)) (Block.ok.part holds19_22 0 3087 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_20 2681 1249) (Block.part data19_21 0 2977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 2681 1249 (by decide +kernel)) (Block.ok.part holds19_21 0 2977 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_19 2495 1434) (Block.part data19_20 0 2681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 2495 1434 (by decide +kernel)) (Block.ok.part holds19_20 0 2681 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_18 2466 1463) (Block.part data19_19 0 2495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 2466 1463 (by decide +kernel)) (Block.ok.part holds19_19 0 2495 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_17 2366 1564) (Block.part data19_18 0 2466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 2366 1564 (by decide +kernel)) (Block.ok.part holds19_18 0 2466 (by decide +kernel)))
