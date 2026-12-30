module

public import PeakReview.Proofs.Edge16S027.Part00013

/-! Terminal root 16. The kernel checks every transition on 161,613 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S027
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3613)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3613 (by decide +kernel))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_18 3960 17) data19_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 3960 17 (by decide +kernel)) holds19_19)

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.part data19_18 138 3822)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_18 138 3822 (by decide +kernel))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_17 329 3648) (Block.part data19_18 0 138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 329 3648 (by decide +kernel)) (Block.ok.part holds19_18 0 138 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_16 546 3431) (Block.part data19_17 0 329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 546 3431 (by decide +kernel)) (Block.ok.part holds19_17 0 329 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_15 603 3373) (Block.part data19_16 0 546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 603 3373 (by decide +kernel)) (Block.ok.part holds19_16 0 546 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_14 744 3233) (Block.part data19_15 0 603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 744 3233 (by decide +kernel)) (Block.ok.part holds19_15 0 603 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_13 865 3112) (Block.part data19_14 0 744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 865 3112 (by decide +kernel)) (Block.ok.part holds19_14 0 744 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_12 1027 2950) (Block.part data19_13 0 865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 1027 2950 (by decide +kernel)) (Block.ok.part holds19_13 0 865 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_11 1189 2788) (Block.part data19_12 0 1027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1189 2788 (by decide +kernel)) (Block.ok.part holds19_12 0 1027 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_10 1111 2865) (Block.part data19_11 0 1189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 1111 2865 (by decide +kernel)) (Block.ok.part holds19_11 0 1189 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_9 1056 2921) (Block.part data19_10 0 1111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 1056 2921 (by decide +kernel)) (Block.ok.part holds19_10 0 1111 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 946 3031) (Block.part data19_9 0 1056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 946 3031 (by decide +kernel)) (Block.ok.part holds19_9 0 1056 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 742 3235) (Block.part data19_8 0 946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 742 3235 (by decide +kernel)) (Block.ok.part holds19_8 0 946 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 363 3614) (Block.part data19_7 0 742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 363 3614 (by decide +kernel)) (Block.ok.part holds19_7 0 742 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 361 3615) (Block.part data19_6 0 363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 361 3615 (by decide +kernel)) (Block.ok.part holds19_6 0 363 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 290 3687) (Block.part data19_5 0 361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 290 3687 (by decide +kernel)) (Block.ok.part holds19_5 0 361 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 313 3664) (Block.part data19_4 0 290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 313 3664 (by decide +kernel)) (Block.ok.part holds19_4 0 290 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 183 3794) (Block.part data19_3 0 313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 183 3794 (by decide +kernel)) (Block.ok.part holds19_3 0 313 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 82 3895) (Block.part data19_2 0 183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 82 3895 (by decide +kernel)) (Block.ok.part holds19_2 0 183 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 82))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 82 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_18 3340 515) data18_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 3340 515 (by decide +kernel)) holds18_19)

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_17 2802 1054) (Block.part data18_18 0 3340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2802 1054 (by decide +kernel)) (Block.ok.part holds18_18 0 3340 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_16 2234 1621) (Block.part data18_17 0 2802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 2234 1621 (by decide +kernel)) (Block.ok.part holds18_17 0 2802 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_15 1677 2179) (Block.part data18_16 0 2234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 1677 2179 (by decide +kernel)) (Block.ok.part holds18_16 0 2234 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_14 1213 2642) (Block.part data18_15 0 1677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 1213 2642 (by decide +kernel)) (Block.ok.part holds18_15 0 1677 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 700 3156) (Block.part data18_14 0 1213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 700 3156 (by decide +kernel)) (Block.ok.part holds18_14 0 1213 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_11 3849 7) (Block.add data18_12 (Block.part data18_13 0 700)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 3849 7 (by decide +kernel)) (Block.ok.add holds18_12 (Block.ok.part holds18_13 0 700 (by decide +kernel))))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_10 3237 618) (Block.part data18_11 0 3849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 3237 618 (by decide +kernel)) (Block.ok.part holds18_11 0 3849 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 2502 1353) (Block.part data18_10 0 3237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 2502 1353 (by decide +kernel)) (Block.ok.part holds18_10 0 3237 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 1752 2104) (Block.part data18_9 0 2502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 1752 2104 (by decide +kernel)) (Block.ok.part holds18_9 0 2502 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 907 2948) (Block.part data18_8 0 1752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 907 2948 (by decide +kernel)) (Block.ok.part holds18_8 0 1752 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 3815 40) (Block.add data18_6 (Block.part data18_7 0 907)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 3815 40 (by decide +kernel)) (Block.ok.add holds18_6 (Block.ok.part holds18_7 0 907 (by decide +kernel))))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 3019 837) (Block.part data18_5 0 3815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3019 837 (by decide +kernel)) (Block.ok.part holds18_5 0 3815 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 2167 1688) (Block.part data18_4 0 3019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2167 1688 (by decide +kernel)) (Block.ok.part holds18_4 0 3019 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 1322 2534) (Block.part data18_3 0 2167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1322 2534 (by decide +kernel)) (Block.ok.part holds18_3 0 2167 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 593 3262) (Block.part data18_2 0 1322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 593 3262 (by decide +kernel)) (Block.ok.part holds18_2 0 1322 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 593 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_15 3100 724) data17_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 3100 724 (by decide +kernel)) holds17_16)

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_14 2384 1441) (Block.part data17_15 0 3100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 2384 1441 (by decide +kernel)) (Block.ok.part holds17_15 0 3100 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_13 1669 2155) (Block.part data17_14 0 2384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 1669 2155 (by decide +kernel)) (Block.ok.part holds17_14 0 2384 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 935 2890) (Block.part data17_13 0 1669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 935 2890 (by decide +kernel)) (Block.ok.part holds17_13 0 1669 (by decide +kernel)))
