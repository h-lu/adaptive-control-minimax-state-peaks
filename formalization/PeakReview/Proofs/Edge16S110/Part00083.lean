module

public import PeakReview.Proofs.Edge16S110.Part00076

/-! Terminal root 16. The kernel checks every transition on 167,495 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_16 : Block.ok 16 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_24 980 2965) (Block.part data15_25 0 3027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 980 2965 (by decide +kernel)) (Block.ok.part holds15_25 0 3027 (by decide +kernel)))

theorem holds14_15 : Block.ok 16 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_22 2770 1174) (Block.add data15_23 (Block.part data15_24 0 980)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 2770 1174 (by decide +kernel)) (Block.ok.add holds15_23 (Block.ok.part holds15_24 0 980 (by decide +kernel))))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_21 622 3323) (Block.part data15_22 0 2770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 622 3323 (by decide +kernel)) (Block.ok.part holds15_22 0 2770 (by decide +kernel)))

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_19 2439 1506) (Block.add data15_20 (Block.part data15_21 0 622)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 2439 1506 (by decide +kernel)) (Block.ok.add holds15_20 (Block.ok.part holds15_21 0 622 (by decide +kernel))))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_18 273 3672) (Block.part data15_19 0 2439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 273 3672 (by decide +kernel)) (Block.ok.part holds15_19 0 2439 (by decide +kernel)))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_16 2030 1914) (Block.add data15_17 (Block.part data15_18 0 273)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 2030 1914 (by decide +kernel)) (Block.ok.add holds15_17 (Block.ok.part holds15_18 0 273 (by decide +kernel))))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_15 18 3927) (Block.part data15_16 0 2030))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 18 3927 (by decide +kernel)) (Block.ok.part holds15_16 0 2030 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_13 1892 2053) (Block.add data15_14 (Block.part data15_15 0 18)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 1892 2053 (by decide +kernel)) (Block.ok.add holds15_14 (Block.ok.part holds15_15 0 18 (by decide +kernel))))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_11 3833 111) (Block.add data15_12 (Block.part data15_13 0 1892)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 3833 111 (by decide +kernel)) (Block.ok.add holds15_12 (Block.ok.part holds15_13 0 1892 (by decide +kernel))))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_10 1767 2178) (Block.part data15_11 0 3833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 1767 2178 (by decide +kernel)) (Block.ok.part holds15_11 0 3833 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 3645 300) (Block.add data15_9 (Block.part data15_10 0 1767)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 3645 300 (by decide +kernel)) (Block.ok.add holds15_9 (Block.ok.part holds15_10 0 1767 (by decide +kernel))))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_7 1739 2206) (Block.part data15_8 0 3645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 1739 2206 (by decide +kernel)) (Block.ok.part holds15_8 0 3645 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 3729 215) (Block.add data15_6 (Block.part data15_7 0 1739)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 3729 215 (by decide +kernel)) (Block.ok.add holds15_6 (Block.ok.part holds15_7 0 1739 (by decide +kernel))))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 1689 2256) (Block.part data15_5 0 3729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 1689 2256 (by decide +kernel)) (Block.ok.part holds15_5 0 3729 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 3745 200) (Block.add data15_3 (Block.part data15_4 0 1689)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 3745 200 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 1689 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1900 2045) (Block.part data15_2 0 3745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1900 2045 (by decide +kernel)) (Block.ok.part holds15_2 0 3745 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1900 (by decide +kernel)))

theorem holds13_18 : Block.ok 16 data13_18 :=
  Block.pass (b := (Block.add (Block.part data14_24 2651 1364) data14_25)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_24 2651 1364 (by decide +kernel)) holds14_25)

theorem holds13_17 : Block.ok 16 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_23 1199 2817) (Block.part data14_24 0 2651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_23 1199 2817 (by decide +kernel)) (Block.ok.part holds14_24 0 2651 (by decide +kernel)))

theorem holds13_16 : Block.ok 16 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_21 3806 210) (Block.add data14_22 (Block.part data14_23 0 1199)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 3806 210 (by decide +kernel)) (Block.ok.add holds14_22 (Block.ok.part holds14_23 0 1199 (by decide +kernel))))

theorem holds13_15 : Block.ok 16 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_20 2417 1598) (Block.part data14_21 0 3806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 2417 1598 (by decide +kernel)) (Block.ok.part holds14_21 0 3806 (by decide +kernel)))

theorem holds13_14 : Block.ok 16 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_19 860 3156) (Block.part data14_20 0 2417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 860 3156 (by decide +kernel)) (Block.ok.part holds14_20 0 2417 (by decide +kernel)))

theorem holds13_13 : Block.ok 16 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_17 3491 525) (Block.add data14_18 (Block.part data14_19 0 860)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 3491 525 (by decide +kernel)) (Block.ok.add holds14_18 (Block.ok.part holds14_19 0 860 (by decide +kernel))))

theorem holds13_12 : Block.ok 16 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_16 2068 1947) (Block.part data14_17 0 3491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 2068 1947 (by decide +kernel)) (Block.ok.part holds14_17 0 3491 (by decide +kernel)))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_15 684 3332) (Block.part data14_16 0 2068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 684 3332 (by decide +kernel)) (Block.ok.part holds14_16 0 2068 (by decide +kernel)))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_13 3209 807) (Block.add data14_14 (Block.part data14_15 0 684)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 3209 807 (by decide +kernel)) (Block.ok.add holds14_14 (Block.ok.part holds14_15 0 684 (by decide +kernel))))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_12 1817 2198) (Block.part data14_13 0 3209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 1817 2198 (by decide +kernel)) (Block.ok.part holds14_13 0 3209 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_11 334 3682) (Block.part data14_12 0 1817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 334 3682 (by decide +kernel)) (Block.ok.part holds14_12 0 1817 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 2907 1109) (Block.add data14_10 (Block.part data14_11 0 334)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 2907 1109 (by decide +kernel)) (Block.ok.add holds14_10 (Block.ok.part holds14_11 0 334 (by decide +kernel))))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_8 1393 2622) (Block.part data14_9 0 2907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 1393 2622 (by decide +kernel)) (Block.ok.part holds14_9 0 2907 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 3971 44) (Block.add data14_7 (Block.part data14_8 0 1393)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 3971 44 (by decide +kernel)) (Block.ok.add holds14_7 (Block.ok.part holds14_8 0 1393 (by decide +kernel))))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 2417 1599) (Block.part data14_6 0 3971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 2417 1599 (by decide +kernel)) (Block.ok.part holds14_6 0 3971 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_4 852 3163) (Block.part data14_5 0 2417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 852 3163 (by decide +kernel)) (Block.ok.part holds14_5 0 2417 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 3244 771) (Block.add data14_3 (Block.part data14_4 0 852)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 3244 771 (by decide +kernel)) (Block.ok.add holds14_3 (Block.ok.part holds14_4 0 852 (by decide +kernel))))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1682 2334) (Block.part data14_2 0 3244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1682 2334 (by decide +kernel)) (Block.ok.part holds14_2 0 3244 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1682 (by decide +kernel)))

theorem holds12_16 : Block.ok 16 data12_16 :=
  Block.pass (b := (Block.part data13_18 171 3828)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_18 171 3828 (by decide +kernel))

theorem holds12_15 : Block.ok 16 data12_15 :=
  Block.pass (b := (Block.add (Block.part data13_17 234 3765) (Block.part data13_18 0 171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_17 234 3765 (by decide +kernel)) (Block.ok.part holds13_18 0 171 (by decide +kernel)))

theorem holds12_14 : Block.ok 16 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_16 139 3860) (Block.part data13_17 0 234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 139 3860 (by decide +kernel)) (Block.ok.part holds13_17 0 234 (by decide +kernel)))

theorem holds12_13 : Block.ok 16 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_14 3920 78) (Block.add data13_15 (Block.part data13_16 0 139)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 3920 78 (by decide +kernel)) (Block.ok.add holds13_15 (Block.ok.part holds13_16 0 139 (by decide +kernel))))

theorem holds12_12 : Block.ok 16 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_13 3486 513) (Block.part data13_14 0 3920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 3486 513 (by decide +kernel)) (Block.ok.part holds13_14 0 3920 (by decide +kernel)))

theorem holds12_11 : Block.ok 16 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_12 2923 1076) (Block.part data13_13 0 3486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 2923 1076 (by decide +kernel)) (Block.ok.part holds13_13 0 3486 (by decide +kernel)))
