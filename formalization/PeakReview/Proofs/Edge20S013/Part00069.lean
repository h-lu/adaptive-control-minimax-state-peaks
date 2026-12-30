module

public import PeakReview.Proofs.Edge20S013.Part00062

/-! Terminal root 20. The kernel checks every transition on 165,333 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_26 : Block.ok 20 data13_26 :=
  Block.pass (b := (Block.add (Block.part data14_33 1901 2087) (Block.part data14_34 0 3033))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_33 1901 2087 (by decide +kernel)) (Block.ok.part holds14_34 0 3033 (by decide +kernel)))

theorem holds13_25 : Block.ok 20 data13_25 :=
  Block.pass (b := (Block.add (Block.part data14_32 716 3271) (Block.part data14_33 0 1901))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_32 716 3271 (by decide +kernel)) (Block.ok.part holds14_33 0 1901 (by decide +kernel)))

theorem holds13_24 : Block.ok 20 data13_24 :=
  Block.pass (b := (Block.add (Block.part data14_30 3622 365) (Block.add data14_31 (Block.part data14_32 0 716)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_30 3622 365 (by decide +kernel)) (Block.ok.add holds14_31 (Block.ok.part holds14_32 0 716 (by decide +kernel))))

theorem holds13_23 : Block.ok 20 data13_23 :=
  Block.pass (b := (Block.add (Block.part data14_29 2335 1653) (Block.part data14_30 0 3622))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_29 2335 1653 (by decide +kernel)) (Block.ok.part holds14_30 0 3622 (by decide +kernel)))

theorem holds13_22 : Block.ok 20 data13_22 :=
  Block.pass (b := (Block.add (Block.part data14_28 1197 2790) (Block.part data14_29 0 2335))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_28 1197 2790 (by decide +kernel)) (Block.ok.part holds14_29 0 2335 (by decide +kernel)))

theorem holds13_21 : Block.ok 20 data13_21 :=
  Block.pass (b := (Block.add (Block.part data14_27 65 3923) (Block.part data14_28 0 1197))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_27 65 3923 (by decide +kernel)) (Block.ok.part holds14_28 0 1197 (by decide +kernel)))

theorem holds13_20 : Block.ok 20 data13_20 :=
  Block.pass (b := (Block.add (Block.part data14_25 2918 1070) (Block.add data14_26 (Block.part data14_27 0 65)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_25 2918 1070 (by decide +kernel)) (Block.ok.add holds14_26 (Block.ok.part holds14_27 0 65 (by decide +kernel))))

theorem holds13_19 : Block.ok 20 data13_19 :=
  Block.pass (b := (Block.add (Block.part data14_24 1716 2271) (Block.part data14_25 0 2918))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_24 1716 2271 (by decide +kernel)) (Block.ok.part holds14_25 0 2918 (by decide +kernel)))

theorem holds13_18 : Block.ok 20 data13_18 :=
  Block.pass (b := (Block.add (Block.part data14_23 487 3501) (Block.part data14_24 0 1716))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_23 487 3501 (by decide +kernel)) (Block.ok.part holds14_24 0 1716 (by decide +kernel)))

theorem holds13_17 : Block.ok 20 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_21 3222 766) (Block.add data14_22 (Block.part data14_23 0 487)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 3222 766 (by decide +kernel)) (Block.ok.add holds14_22 (Block.ok.part holds14_23 0 487 (by decide +kernel))))

theorem holds13_16 : Block.ok 20 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_20 2007 1980) (Block.part data14_21 0 3222))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 2007 1980 (by decide +kernel)) (Block.ok.part holds14_21 0 3222 (by decide +kernel)))

theorem holds13_15 : Block.ok 20 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_19 923 3065) (Block.part data14_20 0 2007))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 923 3065 (by decide +kernel)) (Block.ok.part holds14_20 0 2007 (by decide +kernel)))

theorem holds13_14 : Block.ok 20 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_17 3816 171) (Block.add data14_18 (Block.part data14_19 0 923)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 3816 171 (by decide +kernel)) (Block.ok.add holds14_18 (Block.ok.part holds14_19 0 923 (by decide +kernel))))

theorem holds13_13 : Block.ok 20 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_16 2802 1186) (Block.part data14_17 0 3816))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 2802 1186 (by decide +kernel)) (Block.ok.part holds14_17 0 3816 (by decide +kernel)))

theorem holds13_12 : Block.ok 20 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_15 1809 2178) (Block.part data14_16 0 2802))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 1809 2178 (by decide +kernel)) (Block.ok.part holds14_16 0 2802 (by decide +kernel)))

theorem holds13_11 : Block.ok 20 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_14 861 3127) (Block.part data14_15 0 1809))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 861 3127 (by decide +kernel)) (Block.ok.part holds14_15 0 1809 (by decide +kernel)))

theorem holds13_10 : Block.ok 20 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_12 3816 172) (Block.add data14_13 (Block.part data14_14 0 861)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 3816 172 (by decide +kernel)) (Block.ok.add holds14_13 (Block.ok.part holds14_14 0 861 (by decide +kernel))))

theorem holds13_9 : Block.ok 20 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_11 2684 1303) (Block.part data14_12 0 3816))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 2684 1303 (by decide +kernel)) (Block.ok.part holds14_12 0 3816 (by decide +kernel)))

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 1468 2520) (Block.part data14_11 0 2684))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 1468 2520 (by decide +kernel)) (Block.ok.part holds14_11 0 2684 (by decide +kernel)))

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 167 3820) (Block.part data14_10 0 1468))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 167 3820 (by decide +kernel)) (Block.ok.part holds14_10 0 1468 (by decide +kernel)))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 2917 1070) (Block.add data14_8 (Block.part data14_9 0 167)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 2917 1070 (by decide +kernel)) (Block.ok.add holds14_8 (Block.ok.part holds14_9 0 167 (by decide +kernel))))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 1645 2343) (Block.part data14_7 0 2917))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 1645 2343 (by decide +kernel)) (Block.ok.part holds14_7 0 2917 (by decide +kernel)))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 446 3541) (Block.part data14_6 0 1645))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 446 3541 (by decide +kernel)) (Block.ok.part holds14_6 0 1645 (by decide +kernel)))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 3241 746) (Block.add data14_4 (Block.part data14_5 0 446)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 3241 746 (by decide +kernel)) (Block.ok.add holds14_4 (Block.ok.part holds14_5 0 446 (by decide +kernel))))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2207 1781) (Block.part data14_3 0 3241))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2207 1781 (by decide +kernel)) (Block.ok.part holds14_3 0 3241 (by decide +kernel)))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1035 2952) (Block.part data14_2 0 2207))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1035 2952 (by decide +kernel)) (Block.ok.part holds14_2 0 2207 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1035))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1035 (by decide +kernel)))

theorem holds12_21 : Block.ok 20 data12_21 :=
  Block.pass (b := (Block.add (Block.part data13_26 2847 1082) data13_27)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_26 2847 1082 (by decide +kernel)) holds13_27)

theorem holds12_20 : Block.ok 20 data12_20 :=
  Block.pass (b := (Block.add (Block.part data13_25 1714 2215) (Block.part data13_26 0 2847))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_25 1714 2215 (by decide +kernel)) (Block.ok.part holds13_26 0 2847 (by decide +kernel)))

theorem holds12_19 : Block.ok 20 data12_19 :=
  Block.pass (b := (Block.add (Block.part data13_24 501 3428) (Block.part data13_25 0 1714))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_24 501 3428 (by decide +kernel)) (Block.ok.part holds13_25 0 1714 (by decide +kernel)))

theorem holds12_18 : Block.ok 20 data12_18 :=
  Block.pass (b := (Block.add (Block.part data13_22 3307 622) (Block.add data13_23 (Block.part data13_24 0 501)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_22 3307 622 (by decide +kernel)) (Block.ok.add holds13_23 (Block.ok.part holds13_24 0 501 (by decide +kernel))))

theorem holds12_17 : Block.ok 20 data12_17 :=
  Block.pass (b := (Block.add (Block.part data13_21 2194 1735) (Block.part data13_22 0 3307))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_21 2194 1735 (by decide +kernel)) (Block.ok.part holds13_22 0 3307 (by decide +kernel)))

theorem holds12_16 : Block.ok 20 data12_16 :=
  Block.pass (b := (Block.add (Block.part data13_20 1091 2838) (Block.part data13_21 0 2194))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_20 1091 2838 (by decide +kernel)) (Block.ok.part holds13_21 0 2194 (by decide +kernel)))

theorem holds12_15 : Block.ok 20 data12_15 :=
  Block.pass (b := (Block.add (Block.part data13_18 3783 146) (Block.add data13_19 (Block.part data13_20 0 1091)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_18 3783 146 (by decide +kernel)) (Block.ok.add holds13_19 (Block.ok.part holds13_20 0 1091 (by decide +kernel))))

theorem holds12_14 : Block.ok 20 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_17 2627 1302) (Block.part data13_18 0 3783))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_17 2627 1302 (by decide +kernel)) (Block.ok.part holds13_18 0 3783 (by decide +kernel)))

theorem holds12_13 : Block.ok 20 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_16 1479 2450) (Block.part data13_17 0 2627))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 1479 2450 (by decide +kernel)) (Block.ok.part holds13_17 0 2627 (by decide +kernel)))

theorem holds12_12 : Block.ok 20 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_15 320 3609) (Block.part data13_16 0 1479))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 320 3609 (by decide +kernel)) (Block.ok.part holds13_16 0 1479 (by decide +kernel)))

theorem holds12_11 : Block.ok 20 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_13 3311 618) (Block.add data13_14 (Block.part data13_15 0 320)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 3311 618 (by decide +kernel)) (Block.ok.add holds13_14 (Block.ok.part holds13_15 0 320 (by decide +kernel))))

theorem holds12_10 : Block.ok 20 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_12 2208 1721) (Block.part data13_13 0 3311))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 2208 1721 (by decide +kernel)) (Block.ok.part holds13_13 0 3311 (by decide +kernel)))

theorem holds12_9 : Block.ok 20 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_11 1138 2791) (Block.part data13_12 0 2208))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 1138 2791 (by decide +kernel)) (Block.ok.part holds13_12 0 2208 (by decide +kernel)))

theorem holds12_8 : Block.ok 20 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_10 244 3685) (Block.part data13_11 0 1138))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 244 3685 (by decide +kernel)) (Block.ok.part holds13_11 0 1138 (by decide +kernel)))

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 3341 588) (Block.add data13_9 (Block.part data13_10 0 244)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 3341 588 (by decide +kernel)) (Block.ok.add holds13_9 (Block.ok.part holds13_10 0 244 (by decide +kernel))))
