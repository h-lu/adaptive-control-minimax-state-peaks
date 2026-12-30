module

public import PeakReview.Proofs.Edge20S008.Part00006

/-! Terminal root 20. The kernel checks every transition on 165,246 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_4 : Block.ok 20 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 1796 1975) (Block.part data23_3 0 857))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 1796 1975 (by decide +kernel)) (Block.ok.part holds23_3 0 857 (by decide +kernel)))

theorem holds22_3 : Block.ok 20 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_1 3003 767) (Block.part data23_2 0 1796))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3003 767 (by decide +kernel)) (Block.ok.part holds23_2 0 1796 (by decide +kernel)))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.part data23_1 757 2246)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 757 2246 (by decide +kernel))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2284 1486) (Block.part data23_1 0 757))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2284 1486 (by decide +kernel)) (Block.ok.part holds23_1 0 757 (by decide +kernel)))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2284)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2284 (by decide +kernel))

theorem holds21_23 : Block.ok 20 data21_23 :=
  Block.pass (b := (Block.part data22_17 526 3305)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_17 526 3305 (by decide +kernel))

theorem holds21_22 : Block.ok 20 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_16 1214 2616) (Block.part data22_17 0 526))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 1214 2616 (by decide +kernel)) (Block.ok.part holds22_17 0 526 (by decide +kernel)))

theorem holds21_21 : Block.ok 20 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_15 1692 2138) (Block.part data22_16 0 1214))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 1692 2138 (by decide +kernel)) (Block.ok.part holds22_16 0 1214 (by decide +kernel)))

theorem holds21_20 : Block.ok 20 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_14 2156 1674) (Block.part data22_15 0 1692))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 2156 1674 (by decide +kernel)) (Block.ok.part holds22_15 0 1692 (by decide +kernel)))

theorem holds21_19 : Block.ok 20 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_13 2625 1206) (Block.part data22_14 0 2156))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 2625 1206 (by decide +kernel)) (Block.ok.part holds22_14 0 2156 (by decide +kernel)))

theorem holds21_18 : Block.ok 20 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_12 3210 620) (Block.part data22_13 0 2625))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 3210 620 (by decide +kernel)) (Block.ok.part holds22_13 0 2625 (by decide +kernel)))

theorem holds21_17 : Block.ok 20 data21_17 :=
  Block.pass (b := (Block.part data22_12 190 3020)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_12 190 3020 (by decide +kernel))

theorem holds21_16 : Block.ok 20 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_11 1081 2749) (Block.part data22_12 0 190))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 1081 2749 (by decide +kernel)) (Block.ok.part holds22_12 0 190 (by decide +kernel)))

theorem holds21_15 : Block.ok 20 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_10 1892 1938) (Block.part data22_11 0 1081))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 1892 1938 (by decide +kernel)) (Block.ok.part holds22_11 0 1081 (by decide +kernel)))

theorem holds21_14 : Block.ok 20 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_9 2731 1099) (Block.part data22_10 0 1892))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 2731 1099 (by decide +kernel)) (Block.ok.part holds22_10 0 1892 (by decide +kernel)))

theorem holds21_13 : Block.ok 20 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_8 3665 166) (Block.part data22_9 0 2731))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 3665 166 (by decide +kernel)) (Block.ok.part holds22_9 0 2731 (by decide +kernel)))

theorem holds21_12 : Block.ok 20 data21_12 :=
  Block.pass (b := (Block.part data22_8 776 2889)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_8 776 2889 (by decide +kernel))

theorem holds21_11 : Block.ok 20 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_7 1835 1995) (Block.part data22_8 0 776))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 1835 1995 (by decide +kernel)) (Block.ok.part holds22_8 0 776 (by decide +kernel)))

theorem holds21_10 : Block.ok 20 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_6 3055 775) (Block.part data22_7 0 1835))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 3055 775 (by decide +kernel)) (Block.ok.part holds22_7 0 1835 (by decide +kernel)))

theorem holds21_9 : Block.ok 20 data21_9 :=
  Block.pass (b := (Block.part data22_6 266 2789)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_6 266 2789 (by decide +kernel))

theorem holds21_8 : Block.ok 20 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_5 1350 2480) (Block.part data22_6 0 266))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1350 2480 (by decide +kernel)) (Block.ok.part holds22_6 0 266 (by decide +kernel)))

theorem holds21_7 : Block.ok 20 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_4 2669 1162) (Block.part data22_5 0 1350))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2669 1162 (by decide +kernel)) (Block.ok.part holds22_5 0 1350 (by decide +kernel)))

theorem holds21_6 : Block.ok 20 data21_6 :=
  Block.pass (b := (Block.part data22_4 215 2454)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 215 2454 (by decide +kernel))

theorem holds21_5 : Block.ok 20 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 1330 2500) (Block.part data22_4 0 215))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1330 2500 (by decide +kernel)) (Block.ok.part holds22_4 0 215 (by decide +kernel)))

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 2318 1512) (Block.part data22_3 0 1330))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2318 1512 (by decide +kernel)) (Block.ok.part holds22_3 0 1330 (by decide +kernel)))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 3471 359) (Block.part data22_2 0 2318))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3471 359 (by decide +kernel)) (Block.ok.part holds22_2 0 2318 (by decide +kernel)))

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.part data22_1 993 2478)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 993 2478 (by decide +kernel))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2378 1452) (Block.part data22_1 0 993))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2378 1452 (by decide +kernel)) (Block.ok.part holds22_1 0 993 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2378)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2378 (by decide +kernel))

theorem holds20_30 : Block.ok 20 data20_30 :=
  Block.pass (b := (Block.part data21_23 57 3853)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_23 57 3853 (by decide +kernel))

theorem holds20_29 : Block.ok 20 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_22 145 3765) (Block.part data21_23 0 57))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 145 3765 (by decide +kernel)) (Block.ok.part holds21_23 0 57 (by decide +kernel)))

theorem holds20_28 : Block.ok 20 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_21 520 3389) (Block.part data21_22 0 145))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 520 3389 (by decide +kernel)) (Block.ok.part holds21_22 0 145 (by decide +kernel)))

theorem holds20_27 : Block.ok 20 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_20 759 3151) (Block.part data21_21 0 520))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 759 3151 (by decide +kernel)) (Block.ok.part holds21_21 0 520 (by decide +kernel)))

theorem holds20_26 : Block.ok 20 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_19 1035 2875) (Block.part data21_20 0 759))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 1035 2875 (by decide +kernel)) (Block.ok.part holds21_20 0 759 (by decide +kernel)))

theorem holds20_25 : Block.ok 20 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_18 1379 2530) (Block.part data21_19 0 1035))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 1379 2530 (by decide +kernel)) (Block.ok.part holds21_19 0 1035 (by decide +kernel)))

theorem holds20_24 : Block.ok 20 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_17 1829 2081) (Block.part data21_18 0 1379))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 1829 2081 (by decide +kernel)) (Block.ok.part holds21_18 0 1379 (by decide +kernel)))

theorem holds20_23 : Block.ok 20 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_16 2265 1644) (Block.part data21_17 0 1829))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 2265 1644 (by decide +kernel)) (Block.ok.part holds21_17 0 1829 (by decide +kernel)))

theorem holds20_22 : Block.ok 20 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_15 2776 1134) (Block.part data21_16 0 2265))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 2776 1134 (by decide +kernel)) (Block.ok.part holds21_16 0 2265 (by decide +kernel)))

theorem holds20_21 : Block.ok 20 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_14 3389 521) (Block.part data21_15 0 2776))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 3389 521 (by decide +kernel)) (Block.ok.part holds21_15 0 2776 (by decide +kernel)))

theorem holds20_20 : Block.ok 20 data20_20 :=
  Block.pass (b := (Block.part data21_14 195 3194)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_14 195 3194 (by decide +kernel))

theorem holds20_19 : Block.ok 20 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_13 1001 2908) (Block.part data21_14 0 195))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 1001 2908 (by decide +kernel)) (Block.ok.part holds21_14 0 195 (by decide +kernel)))

theorem holds20_18 : Block.ok 20 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_12 1762 2148) (Block.part data21_13 0 1001))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 1762 2148 (by decide +kernel)) (Block.ok.part holds21_13 0 1001 (by decide +kernel)))
