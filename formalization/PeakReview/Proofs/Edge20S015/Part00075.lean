module

public import PeakReview.Proofs.Edge20S015.Part00068

/-! Terminal root 20. The kernel checks every transition on 163,597 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S015
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds12_9 : Block.ok 20 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_11 813 3208) (Block.part data13_12 0 1793))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 813 3208 (by decide +kernel)) (Block.ok.part holds13_12 0 1793 (by decide +kernel)))

theorem holds12_8 : Block.ok 20 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_9 3893 128) (Block.add data13_10 (Block.part data13_11 0 813)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 3893 128 (by decide +kernel)) (Block.ok.add holds13_10 (Block.ok.part holds13_11 0 813 (by decide +kernel))))

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 2955 1065) (Block.part data13_9 0 3893))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 2955 1065 (by decide +kernel)) (Block.ok.part holds13_9 0 3893 (by decide +kernel)))

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 1988 2033) (Block.part data13_8 0 2955))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 1988 2033 (by decide +kernel)) (Block.ok.part holds13_8 0 2955 (by decide +kernel)))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_6 1085 2936) (Block.part data13_7 0 1988))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 1085 2936 (by decide +kernel)) (Block.ok.part holds13_7 0 1988 (by decide +kernel)))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 4015 5) (Block.add data13_5 (Block.part data13_6 0 1085)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 4015 5 (by decide +kernel)) (Block.ok.add holds13_5 (Block.ok.part holds13_6 0 1085 (by decide +kernel))))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2959 1062) (Block.part data13_4 0 4015))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2959 1062 (by decide +kernel)) (Block.ok.part holds13_4 0 4015 (by decide +kernel)))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 2027 1994) (Block.part data13_3 0 2959))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 2027 1994 (by decide +kernel)) (Block.ok.part holds13_3 0 2959 (by decide +kernel)))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 1097 2924) (Block.part data13_2 0 2027))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 1097 2924 (by decide +kernel)) (Block.ok.part holds13_2 0 2027 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 1097))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 1097 (by decide +kernel)))

theorem holds11_22 : Block.ok 20 data11_22 :=
  Block.pass (b := (Block.part data12_24 226 3668)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_24 226 3668 (by decide +kernel))

theorem holds11_21 : Block.ok 20 data11_21 :=
  Block.pass (b := (Block.add (Block.part data12_23 269 3625) (Block.part data12_24 0 226))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_23 269 3625 (by decide +kernel)) (Block.ok.part holds12_24 0 226 (by decide +kernel)))

theorem holds11_20 : Block.ok 20 data11_20 :=
  Block.pass (b := (Block.add (Block.part data12_22 270 3624) (Block.part data12_23 0 269))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_22 270 3624 (by decide +kernel)) (Block.ok.part holds12_23 0 269 (by decide +kernel)))

theorem holds11_19 : Block.ok 20 data11_19 :=
  Block.pass (b := (Block.add (Block.part data12_21 221 3673) (Block.part data12_22 0 270))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_21 221 3673 (by decide +kernel)) (Block.ok.part holds12_22 0 270 (by decide +kernel)))

theorem holds11_18 : Block.ok 20 data11_18 :=
  Block.pass (b := (Block.add (Block.part data12_20 85 3809) (Block.part data12_21 0 221))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_20 85 3809 (by decide +kernel)) (Block.ok.part holds12_21 0 221 (by decide +kernel)))

theorem holds11_17 : Block.ok 20 data11_17 :=
  Block.pass (b := (Block.add (Block.part data12_18 3748 146) (Block.add data12_19 (Block.part data12_20 0 85)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_18 3748 146 (by decide +kernel)) (Block.ok.add holds12_19 (Block.ok.part holds12_20 0 85 (by decide +kernel))))

theorem holds11_16 : Block.ok 20 data11_16 :=
  Block.pass (b := (Block.add (Block.part data12_17 3398 496) (Block.part data12_18 0 3748))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_17 3398 496 (by decide +kernel)) (Block.ok.part holds12_18 0 3748 (by decide +kernel)))

theorem holds11_15 : Block.ok 20 data11_15 :=
  Block.pass (b := (Block.add (Block.part data12_16 3182 712) (Block.part data12_17 0 3398))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_16 3182 712 (by decide +kernel)) (Block.ok.part holds12_17 0 3398 (by decide +kernel)))

theorem holds11_14 : Block.ok 20 data11_14 :=
  Block.pass (b := (Block.add (Block.part data12_15 2950 944) (Block.part data12_16 0 3182))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_15 2950 944 (by decide +kernel)) (Block.ok.part holds12_16 0 3182 (by decide +kernel)))

theorem holds11_13 : Block.ok 20 data11_13 :=
  Block.pass (b := (Block.add (Block.part data12_14 2770 1124) (Block.part data12_15 0 2950))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_14 2770 1124 (by decide +kernel)) (Block.ok.part holds12_15 0 2950 (by decide +kernel)))

theorem holds11_12 : Block.ok 20 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_13 2590 1304) (Block.part data12_14 0 2770))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 2590 1304 (by decide +kernel)) (Block.ok.part holds12_14 0 2770 (by decide +kernel)))

theorem holds11_11 : Block.ok 20 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_12 2361 1533) (Block.part data12_13 0 2590))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 2361 1533 (by decide +kernel)) (Block.ok.part holds12_13 0 2590 (by decide +kernel)))

theorem holds11_10 : Block.ok 20 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_11 1967 1927) (Block.part data12_12 0 2361))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 1967 1927 (by decide +kernel)) (Block.ok.part holds12_12 0 2361 (by decide +kernel)))

theorem holds11_9 : Block.ok 20 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_10 1449 2445) (Block.part data12_11 0 1967))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 1449 2445 (by decide +kernel)) (Block.ok.part holds12_11 0 1967 (by decide +kernel)))

theorem holds11_8 : Block.ok 20 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_9 1039 2855) (Block.part data12_10 0 1449))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 1039 2855 (by decide +kernel)) (Block.ok.part holds12_10 0 1449 (by decide +kernel)))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_8 695 3199) (Block.part data12_9 0 1039))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 695 3199 (by decide +kernel)) (Block.ok.part holds12_9 0 1039 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_7 357 3537) (Block.part data12_8 0 695))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 357 3537 (by decide +kernel)) (Block.ok.part holds12_8 0 695 (by decide +kernel)))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 3743 151) (Block.add data12_6 (Block.part data12_7 0 357)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 3743 151 (by decide +kernel)) (Block.ok.add holds12_6 (Block.ok.part holds12_7 0 357 (by decide +kernel))))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 3073 821) (Block.part data12_5 0 3743))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 3073 821 (by decide +kernel)) (Block.ok.part holds12_5 0 3743 (by decide +kernel)))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 2356 1538) (Block.part data12_4 0 3073))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2356 1538 (by decide +kernel)) (Block.ok.part holds12_4 0 3073 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 1613 2281) (Block.part data12_3 0 2356))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 1613 2281 (by decide +kernel)) (Block.ok.part holds12_3 0 2356 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 822 3072) (Block.part data12_2 0 1613))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 822 3072 (by decide +kernel)) (Block.ok.part holds12_2 0 1613 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 822))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 822 (by decide +kernel)))

theorem holds10_21 : Block.ok 20 data10_21 :=
  Block.pass (b := (Block.add (Block.part data11_21 3856 41) data11_22)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_21 3856 41 (by decide +kernel)) holds11_22)

theorem holds10_20 : Block.ok 20 data10_20 :=
  Block.pass (b := (Block.part data11_21 46 3810)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_21 46 3810 (by decide +kernel))

theorem holds10_19 : Block.ok 20 data10_19 :=
  Block.pass (b := (Block.add (Block.part data11_20 244 3653) (Block.part data11_21 0 46))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_20 244 3653 (by decide +kernel)) (Block.ok.part holds11_21 0 46 (by decide +kernel)))

theorem holds10_18 : Block.ok 20 data10_18 :=
  Block.pass (b := (Block.add (Block.part data11_19 291 3606) (Block.part data11_20 0 244))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_19 291 3606 (by decide +kernel)) (Block.ok.part holds11_20 0 244 (by decide +kernel)))

theorem holds10_17 : Block.ok 20 data10_17 :=
  Block.pass (b := (Block.add (Block.part data11_18 356 3541) (Block.part data11_19 0 291))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_18 356 3541 (by decide +kernel)) (Block.ok.part holds11_19 0 291 (by decide +kernel)))

theorem holds10_16 : Block.ok 20 data10_16 :=
  Block.pass (b := (Block.add (Block.part data11_17 389 3508) (Block.part data11_18 0 356))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_17 389 3508 (by decide +kernel)) (Block.ok.part holds11_18 0 356 (by decide +kernel)))

theorem holds10_15 : Block.ok 20 data10_15 :=
  Block.pass (b := (Block.add (Block.part data11_16 388 3509) (Block.part data11_17 0 389))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_16 388 3509 (by decide +kernel)) (Block.ok.part holds11_17 0 389 (by decide +kernel)))

theorem holds10_14 : Block.ok 20 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_15 321 3576) (Block.part data11_16 0 388))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_15 321 3576 (by decide +kernel)) (Block.ok.part holds11_16 0 388 (by decide +kernel)))

theorem holds10_13 : Block.ok 20 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_14 156 3741) (Block.part data11_15 0 321))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_14 156 3741 (by decide +kernel)) (Block.ok.part holds11_15 0 321 (by decide +kernel)))
