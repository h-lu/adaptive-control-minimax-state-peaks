module

public import PeakReview.Proofs.Edge20S011.Part00027

/-! Terminal root 20. The kernel checks every transition on 166,696 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_34 : Block.ok 20 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_31 3267 676) (Block.part data18_32 0 2715))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 3267 676 (by decide +kernel)) (Block.ok.part holds18_32 0 2715 (by decide +kernel)))

theorem holds17_33 : Block.ok 20 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_30 3631 311) (Block.part data18_31 0 3267))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 3631 311 (by decide +kernel)) (Block.ok.part holds18_31 0 3267 (by decide +kernel)))

theorem holds17_32 : Block.ok 20 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_29 3876 66) (Block.part data18_30 0 3631))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 3876 66 (by decide +kernel)) (Block.ok.part holds18_30 0 3631 (by decide +kernel)))

theorem holds17_31 : Block.ok 20 data17_31 :=
  Block.pass (b := (Block.part data18_29 235 3641)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_29 235 3641 (by decide +kernel))

theorem holds17_30 : Block.ok 20 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_28 554 3388) (Block.part data18_29 0 235))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 554 3388 (by decide +kernel)) (Block.ok.part holds18_29 0 235 (by decide +kernel)))

theorem holds17_29 : Block.ok 20 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_27 850 3093) (Block.part data18_28 0 554))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 850 3093 (by decide +kernel)) (Block.ok.part holds18_28 0 554 (by decide +kernel)))

theorem holds17_28 : Block.ok 20 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_26 1017 2925) (Block.part data18_27 0 850))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 1017 2925 (by decide +kernel)) (Block.ok.part holds18_27 0 850 (by decide +kernel)))

theorem holds17_27 : Block.ok 20 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_25 1127 2815) (Block.part data18_26 0 1017))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 1127 2815 (by decide +kernel)) (Block.ok.part holds18_26 0 1017 (by decide +kernel)))

theorem holds17_26 : Block.ok 20 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_24 1107 2835) (Block.part data18_25 0 1127))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 1107 2835 (by decide +kernel)) (Block.ok.part holds18_25 0 1127 (by decide +kernel)))

theorem holds17_25 : Block.ok 20 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_23 1214 2729) (Block.part data18_24 0 1107))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 1214 2729 (by decide +kernel)) (Block.ok.part holds18_24 0 1107 (by decide +kernel)))

theorem holds17_24 : Block.ok 20 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_22 1220 2722) (Block.part data18_23 0 1214))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 1220 2722 (by decide +kernel)) (Block.ok.part holds18_23 0 1214 (by decide +kernel)))

theorem holds17_23 : Block.ok 20 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_21 1133 2809) (Block.part data18_22 0 1220))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 1133 2809 (by decide +kernel)) (Block.ok.part holds18_22 0 1220 (by decide +kernel)))

theorem holds17_22 : Block.ok 20 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_20 1163 2779) (Block.part data18_21 0 1133))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 1163 2779 (by decide +kernel)) (Block.ok.part holds18_21 0 1133 (by decide +kernel)))

theorem holds17_21 : Block.ok 20 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_19 1135 2808) (Block.part data18_20 0 1163))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 1135 2808 (by decide +kernel)) (Block.ok.part holds18_20 0 1163 (by decide +kernel)))

theorem holds17_20 : Block.ok 20 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_18 1001 2941) (Block.part data18_19 0 1135))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 1001 2941 (by decide +kernel)) (Block.ok.part holds18_19 0 1135 (by decide +kernel)))

theorem holds17_19 : Block.ok 20 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_17 1176 2766) (Block.part data18_18 0 1001))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 1176 2766 (by decide +kernel)) (Block.ok.part holds18_18 0 1001 (by decide +kernel)))

theorem holds17_18 : Block.ok 20 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_16 1386 2556) (Block.part data18_17 0 1176))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 1386 2556 (by decide +kernel)) (Block.ok.part holds18_17 0 1176 (by decide +kernel)))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_15 1353 2590) (Block.part data18_16 0 1386))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 1353 2590 (by decide +kernel)) (Block.ok.part holds18_16 0 1386 (by decide +kernel)))

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_14 1331 2611) (Block.part data18_15 0 1353))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 1331 2611 (by decide +kernel)) (Block.ok.part holds18_15 0 1353 (by decide +kernel)))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_13 1595 2347) (Block.part data18_14 0 1331))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 1595 2347 (by decide +kernel)) (Block.ok.part holds18_14 0 1331 (by decide +kernel)))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_12 1800 2142) (Block.part data18_13 0 1595))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 1800 2142 (by decide +kernel)) (Block.ok.part holds18_13 0 1595 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_11 2207 1736) (Block.part data18_12 0 1800))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 2207 1736 (by decide +kernel)) (Block.ok.part holds18_12 0 1800 (by decide +kernel)))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_10 2742 1200) (Block.part data18_11 0 2207))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 2742 1200 (by decide +kernel)) (Block.ok.part holds18_11 0 2207 (by decide +kernel)))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_9 3240 702) (Block.part data18_10 0 2742))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3240 702 (by decide +kernel)) (Block.ok.part holds18_10 0 2742 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_8 3487 455) (Block.part data18_9 0 3240))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 3487 455 (by decide +kernel)) (Block.ok.part holds18_9 0 3240 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_7 3794 149) (Block.part data18_8 0 3487))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 3794 149 (by decide +kernel)) (Block.ok.part holds18_8 0 3487 (by decide +kernel)))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.part data18_7 117 3677)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_7 117 3677 (by decide +kernel))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 336 3606) (Block.part data18_7 0 117))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 336 3606 (by decide +kernel)) (Block.ok.part holds18_7 0 117 (by decide +kernel)))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 776 3166) (Block.part data18_6 0 336))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 776 3166 (by decide +kernel)) (Block.ok.part holds18_6 0 336 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 900 3042) (Block.part data18_5 0 776))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 900 3042 (by decide +kernel)) (Block.ok.part holds18_5 0 776 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 1227 2716) (Block.part data18_4 0 900))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 1227 2716 (by decide +kernel)) (Block.ok.part holds18_4 0 900 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 1767 2175) (Block.part data18_3 0 1227))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1767 2175 (by decide +kernel)) (Block.ok.part holds18_3 0 1227 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 2361 1581) (Block.part data18_2 0 1767))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 2361 1581 (by decide +kernel)) (Block.ok.part holds18_2 0 1767 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3115 827) (Block.part data18_1 0 2361))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3115 827 (by decide +kernel)) (Block.ok.part holds18_1 0 2361 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3115)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3115 (by decide +kernel))

theorem holds16_39 : Block.ok 20 data16_39 :=
  Block.pass (b := (Block.add (Block.part data17_40 3552 409) data17_41)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_40 3552 409 (by decide +kernel)) holds17_41)

theorem holds16_38 : Block.ok 20 data16_38 :=
  Block.pass (b := (Block.add (Block.part data17_39 3523 438) (Block.part data17_40 0 3552))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 3523 438 (by decide +kernel)) (Block.ok.part holds17_40 0 3552 (by decide +kernel)))

theorem holds16_37 : Block.ok 20 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_38 3420 540) (Block.part data17_39 0 3523))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 3420 540 (by decide +kernel)) (Block.ok.part holds17_39 0 3523 (by decide +kernel)))

theorem holds16_36 : Block.ok 20 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_37 3322 639) (Block.part data17_38 0 3420))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 3322 639 (by decide +kernel)) (Block.ok.part holds17_38 0 3420 (by decide +kernel)))

theorem holds16_35 : Block.ok 20 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_36 3299 662) (Block.part data17_37 0 3322))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 3299 662 (by decide +kernel)) (Block.ok.part holds17_37 0 3322 (by decide +kernel)))

theorem holds16_34 : Block.ok 20 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_35 3181 779) (Block.part data17_36 0 3299))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 3181 779 (by decide +kernel)) (Block.ok.part holds17_36 0 3299 (by decide +kernel)))

theorem holds16_33 : Block.ok 20 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_34 3129 832) (Block.part data17_35 0 3181))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 3129 832 (by decide +kernel)) (Block.ok.part holds17_35 0 3181 (by decide +kernel)))
