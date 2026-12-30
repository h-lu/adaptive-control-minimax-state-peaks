module

public import PeakReview.Proofs.Edge16S078.Part00062

/-! Terminal root 16. The kernel checks every transition on 166,643 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_29 : Block.ok 16 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_36 1283 2701) (Block.part data17_37 0 2549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 1283 2701 (by decide +kernel)) (Block.ok.part holds17_37 0 2549 (by decide +kernel)))

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_35 33 3950) (Block.part data17_36 0 1283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 33 3950 (by decide +kernel)) (Block.ok.part holds17_36 0 1283 (by decide +kernel)))

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_33 2914 1069) (Block.add data17_34 (Block.part data17_35 0 33)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 2914 1069 (by decide +kernel)) (Block.ok.add holds17_34 (Block.ok.part holds17_35 0 33 (by decide +kernel))))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_32 1832 2152) (Block.part data17_33 0 2914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 1832 2152 (by decide +kernel)) (Block.ok.part holds17_33 0 2914 (by decide +kernel)))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_31 778 3205) (Block.part data17_32 0 1832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 778 3205 (by decide +kernel)) (Block.ok.part holds17_32 0 1832 (by decide +kernel)))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_29 3812 172) (Block.add data17_30 (Block.part data17_31 0 778)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 3812 172 (by decide +kernel)) (Block.ok.add holds17_30 (Block.ok.part holds17_31 0 778 (by decide +kernel))))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_28 2733 1250) (Block.part data17_29 0 3812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 2733 1250 (by decide +kernel)) (Block.ok.part holds17_29 0 3812 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_27 1600 2384) (Block.part data17_28 0 2733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 1600 2384 (by decide +kernel)) (Block.ok.part holds17_28 0 2733 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_26 413 3570) (Block.part data17_27 0 1600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 413 3570 (by decide +kernel)) (Block.ok.part holds17_27 0 1600 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_24 3400 584) (Block.add data17_25 (Block.part data17_26 0 413)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 3400 584 (by decide +kernel)) (Block.ok.add holds17_25 (Block.ok.part holds17_26 0 413 (by decide +kernel))))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_23 2287 1696) (Block.part data17_24 0 3400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 2287 1696 (by decide +kernel)) (Block.ok.part holds17_24 0 3400 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_22 1230 2754) (Block.part data17_23 0 2287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 1230 2754 (by decide +kernel)) (Block.ok.part holds17_23 0 2287 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_21 192 3791) (Block.part data17_22 0 1230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 192 3791 (by decide +kernel)) (Block.ok.part holds17_22 0 1230 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_19 3246 737) (Block.add data17_20 (Block.part data17_21 0 192)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 3246 737 (by decide +kernel)) (Block.ok.add holds17_20 (Block.ok.part holds17_21 0 192 (by decide +kernel))))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_18 2175 1809) (Block.part data17_19 0 3246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 2175 1809 (by decide +kernel)) (Block.ok.part holds17_19 0 3246 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_17 1189 2795) (Block.part data17_18 0 2175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 1189 2795 (by decide +kernel)) (Block.ok.part holds17_18 0 2175 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_16 535 3448) (Block.part data17_17 0 1189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 535 3448 (by decide +kernel)) (Block.ok.part holds17_17 0 1189 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_14 3397 586) (Block.add data17_15 (Block.part data17_16 0 535)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 3397 586 (by decide +kernel)) (Block.ok.add holds17_15 (Block.ok.part holds17_16 0 535 (by decide +kernel))))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_13 2460 1524) (Block.part data17_14 0 3397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 2460 1524 (by decide +kernel)) (Block.ok.part holds17_14 0 3397 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 1552 2432) (Block.part data17_13 0 2460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 1552 2432 (by decide +kernel)) (Block.ok.part holds17_13 0 2460 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 518 3465) (Block.part data17_12 0 1552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 518 3465 (by decide +kernel)) (Block.ok.part holds17_12 0 1552 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 3523 460) (Block.add data17_10 (Block.part data17_11 0 518)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 3523 460 (by decide +kernel)) (Block.ok.add holds17_10 (Block.ok.part holds17_11 0 518 (by decide +kernel))))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 2680 1304) (Block.part data17_9 0 3523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 2680 1304 (by decide +kernel)) (Block.ok.part holds17_9 0 3523 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 1757 2226) (Block.part data17_8 0 2680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1757 2226 (by decide +kernel)) (Block.ok.part holds17_8 0 2680 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 1083 2901) (Block.part data17_7 0 1757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1083 2901 (by decide +kernel)) (Block.ok.part holds17_7 0 1757 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 250 3734) (Block.part data17_6 0 1083))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 250 3734 (by decide +kernel)) (Block.ok.part holds17_6 0 1083 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3382 602) (Block.add data17_4 (Block.part data17_5 0 250)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3382 602 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 250 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2343 1640) (Block.part data17_3 0 3382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2343 1640 (by decide +kernel)) (Block.ok.part holds17_3 0 3382 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1357 2627) (Block.part data17_2 0 2343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1357 2627 (by decide +kernel)) (Block.ok.part holds17_2 0 2343 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1357 (by decide +kernel)))

theorem holds15_35 : Block.ok 16 data15_35 :=
  Block.pass (b := (Block.add (Block.part data16_50 1943 2016) data16_51)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_50 1943 2016 (by decide +kernel)) holds16_51)

theorem holds15_34 : Block.ok 16 data15_34 :=
  Block.pass (b := (Block.add (Block.part data16_49 10 3949) (Block.part data16_50 0 1943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_49 10 3949 (by decide +kernel)) (Block.ok.part holds16_50 0 1943 (by decide +kernel)))

theorem holds15_33 : Block.ok 16 data15_33 :=
  Block.pass (b := (Block.add (Block.part data16_47 2097 1862) (Block.add data16_48 (Block.part data16_49 0 10)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_47 2097 1862 (by decide +kernel)) (Block.ok.add holds16_48 (Block.ok.part holds16_49 0 10 (by decide +kernel))))

theorem holds15_32 : Block.ok 16 data15_32 :=
  Block.pass (b := (Block.add (Block.part data16_46 147 3812) (Block.part data16_47 0 2097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_46 147 3812 (by decide +kernel)) (Block.ok.part holds16_47 0 2097 (by decide +kernel)))

theorem holds15_31 : Block.ok 16 data15_31 :=
  Block.pass (b := (Block.add (Block.part data16_44 2105 1854) (Block.add data16_45 (Block.part data16_46 0 147)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_44 2105 1854 (by decide +kernel)) (Block.ok.add holds16_45 (Block.ok.part holds16_46 0 147 (by decide +kernel))))

theorem holds15_30 : Block.ok 16 data15_30 :=
  Block.pass (b := (Block.add (Block.part data16_43 219 3740) (Block.part data16_44 0 2105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_43 219 3740 (by decide +kernel)) (Block.ok.part holds16_44 0 2105 (by decide +kernel)))

theorem holds15_29 : Block.ok 16 data15_29 :=
  Block.pass (b := (Block.add (Block.part data16_41 2334 1625) (Block.add data16_42 (Block.part data16_43 0 219)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_41 2334 1625 (by decide +kernel)) (Block.ok.add holds16_42 (Block.ok.part holds16_43 0 219 (by decide +kernel))))

theorem holds15_28 : Block.ok 16 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_40 500 3459) (Block.part data16_41 0 2334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_40 500 3459 (by decide +kernel)) (Block.ok.part holds16_41 0 2334 (by decide +kernel)))

theorem holds15_27 : Block.ok 16 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_38 2650 1309) (Block.add data16_39 (Block.part data16_40 0 500)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_38 2650 1309 (by decide +kernel)) (Block.ok.add holds16_39 (Block.ok.part holds16_40 0 500 (by decide +kernel))))

theorem holds15_26 : Block.ok 16 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_37 875 3084) (Block.part data16_38 0 2650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_37 875 3084 (by decide +kernel)) (Block.ok.part holds16_38 0 2650 (by decide +kernel)))

theorem holds15_25 : Block.ok 16 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_35 3056 903) (Block.add data16_36 (Block.part data16_37 0 875)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_35 3056 903 (by decide +kernel)) (Block.ok.add holds16_36 (Block.ok.part holds16_37 0 875 (by decide +kernel))))

theorem holds15_24 : Block.ok 16 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_34 1300 2659) (Block.part data16_35 0 3056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_34 1300 2659 (by decide +kernel)) (Block.ok.part holds16_35 0 3056 (by decide +kernel)))
