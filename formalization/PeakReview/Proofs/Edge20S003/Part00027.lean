module

public import PeakReview.Proofs.Edge20S003.Part00020

/-! Terminal root 20. The kernel checks every transition on 168,295 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3287 741) (Block.part data19_1 0 2347))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3287 741 (by decide +kernel)) (Block.ok.part holds19_1 0 2347 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3287)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3287 (by decide +kernel))

theorem holds17_30 : Block.ok 20 data17_30 :=
  Block.pass (b := (Block.part data18_28 154 3809)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_28 154 3809 (by decide +kernel))

theorem holds17_29 : Block.ok 20 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_27 426 3536) (Block.part data18_28 0 154))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 426 3536 (by decide +kernel)) (Block.ok.part holds18_28 0 154 (by decide +kernel)))

theorem holds17_28 : Block.ok 20 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_26 742 3220) (Block.part data18_27 0 426))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 742 3220 (by decide +kernel)) (Block.ok.part holds18_27 0 426 (by decide +kernel)))

theorem holds17_27 : Block.ok 20 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_25 898 3065) (Block.part data18_26 0 742))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 898 3065 (by decide +kernel)) (Block.ok.part holds18_26 0 742 (by decide +kernel)))

theorem holds17_26 : Block.ok 20 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_24 1122 2840) (Block.part data18_25 0 898))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 1122 2840 (by decide +kernel)) (Block.ok.part holds18_25 0 898 (by decide +kernel)))

theorem holds17_25 : Block.ok 20 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_23 1412 2550) (Block.part data18_24 0 1122))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 1412 2550 (by decide +kernel)) (Block.ok.part holds18_24 0 1122 (by decide +kernel)))

theorem holds17_24 : Block.ok 20 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_22 1925 2037) (Block.part data18_23 0 1412))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 1925 2037 (by decide +kernel)) (Block.ok.part holds18_23 0 1412 (by decide +kernel)))

theorem holds17_23 : Block.ok 20 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_21 2417 1546) (Block.part data18_22 0 1925))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 2417 1546 (by decide +kernel)) (Block.ok.part holds18_22 0 1925 (by decide +kernel)))

theorem holds17_22 : Block.ok 20 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_20 2731 1231) (Block.part data18_21 0 2417))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 2731 1231 (by decide +kernel)) (Block.ok.part holds18_21 0 2417 (by decide +kernel)))

theorem holds17_21 : Block.ok 20 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_19 2815 1147) (Block.part data18_20 0 2731))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 2815 1147 (by decide +kernel)) (Block.ok.part holds18_20 0 2731 (by decide +kernel)))

theorem holds17_20 : Block.ok 20 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_18 2946 1017) (Block.part data18_19 0 2815))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 2946 1017 (by decide +kernel)) (Block.ok.part holds18_19 0 2815 (by decide +kernel)))

theorem holds17_19 : Block.ok 20 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_17 3343 619) (Block.part data18_18 0 2946))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 3343 619 (by decide +kernel)) (Block.ok.part holds18_18 0 2946 (by decide +kernel)))

theorem holds17_18 : Block.ok 20 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_16 3492 470) (Block.part data18_17 0 3343))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 3492 470 (by decide +kernel)) (Block.ok.part holds18_17 0 3343 (by decide +kernel)))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_15 3541 421) (Block.part data18_16 0 3492))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 3541 421 (by decide +kernel)) (Block.ok.part holds18_16 0 3492 (by decide +kernel)))

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_14 3643 320) (Block.part data18_15 0 3541))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3643 320 (by decide +kernel)) (Block.ok.part holds18_15 0 3541 (by decide +kernel)))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_13 3757 205) (Block.part data18_14 0 3643))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3757 205 (by decide +kernel)) (Block.ok.part holds18_14 0 3643 (by decide +kernel)))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_12 3874 88) (Block.part data18_13 0 3757))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 3874 88 (by decide +kernel)) (Block.ok.part holds18_13 0 3757 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.part data18_12 103 3771)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_12 103 3771 (by decide +kernel))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_11 247 3715) (Block.part data18_12 0 103))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 247 3715 (by decide +kernel)) (Block.ok.part holds18_12 0 103 (by decide +kernel)))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_10 451 3512) (Block.part data18_11 0 247))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 451 3512 (by decide +kernel)) (Block.ok.part holds18_11 0 247 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_9 602 3360) (Block.part data18_10 0 451))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 602 3360 (by decide +kernel)) (Block.ok.part holds18_10 0 451 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_8 684 3278) (Block.part data18_9 0 602))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 684 3278 (by decide +kernel)) (Block.ok.part holds18_9 0 602 (by decide +kernel)))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_7 902 3061) (Block.part data18_8 0 684))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 902 3061 (by decide +kernel)) (Block.ok.part holds18_8 0 684 (by decide +kernel)))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 1308 2654) (Block.part data18_7 0 902))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1308 2654 (by decide +kernel)) (Block.ok.part holds18_7 0 902 (by decide +kernel)))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 1773 2189) (Block.part data18_6 0 1308))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 1773 2189 (by decide +kernel)) (Block.ok.part holds18_6 0 1308 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 2182 1780) (Block.part data18_5 0 1773))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 2182 1780 (by decide +kernel)) (Block.ok.part holds18_5 0 1773 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 2565 1398) (Block.part data18_4 0 2182))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2565 1398 (by decide +kernel)) (Block.ok.part holds18_4 0 2182 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 2895 1067) (Block.part data18_3 0 2565))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2895 1067 (by decide +kernel)) (Block.ok.part holds18_3 0 2565 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 3198 764) (Block.part data18_2 0 2895))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 3198 764 (by decide +kernel)) (Block.ok.part holds18_2 0 2895 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3636 326) (Block.part data18_1 0 3198))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3636 326 (by decide +kernel)) (Block.ok.part holds18_1 0 3198 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3636)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3636 (by decide +kernel))

theorem holds16_30 : Block.ok 20 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_29 3825 193) data17_30)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 3825 193 (by decide +kernel)) holds17_30)

theorem holds16_29 : Block.ok 20 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_28 3862 156) (Block.part data17_29 0 3825))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 3862 156 (by decide +kernel)) (Block.ok.part holds17_29 0 3825 (by decide +kernel)))

theorem holds16_28 : Block.ok 20 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_27 3994 24) (Block.part data17_28 0 3862))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 3994 24 (by decide +kernel)) (Block.ok.part holds17_28 0 3862 (by decide +kernel)))

theorem holds16_27 : Block.ok 20 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_26 3864 154) (Block.part data17_27 0 3994))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 3864 154 (by decide +kernel)) (Block.ok.part holds17_27 0 3994 (by decide +kernel)))

theorem holds16_26 : Block.ok 20 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_25 3874 144) (Block.part data17_26 0 3864))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 3874 144 (by decide +kernel)) (Block.ok.part holds17_26 0 3864 (by decide +kernel)))

theorem holds16_25 : Block.ok 20 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_24 3960 58) (Block.part data17_25 0 3874))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 3960 58 (by decide +kernel)) (Block.ok.part holds17_25 0 3874 (by decide +kernel)))

theorem holds16_24 : Block.ok 20 data16_24 :=
  Block.pass (b := (Block.part data17_24 38 3922)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_24 38 3922 (by decide +kernel))

theorem holds16_23 : Block.ok 20 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_23 153 3865) (Block.part data17_24 0 38))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 153 3865 (by decide +kernel)) (Block.ok.part holds17_24 0 38 (by decide +kernel)))

theorem holds16_22 : Block.ok 20 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_22 197 3821) (Block.part data17_23 0 153))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 197 3821 (by decide +kernel)) (Block.ok.part holds17_23 0 153 (by decide +kernel)))
