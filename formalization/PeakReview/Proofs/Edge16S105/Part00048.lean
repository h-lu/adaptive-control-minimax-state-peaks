module

public import PeakReview.Proofs.Edge16S105.Part00041

/-! Terminal root 16. The kernel checks every transition on 167,822 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S105
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 968 3011) (Block.part data22_6 0 516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 968 3011 (by decide +kernel)) (Block.ok.part holds22_6 0 516 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 1726 2252) (Block.part data22_5 0 968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1726 2252 (by decide +kernel)) (Block.ok.part holds22_5 0 968 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 2341 1638) (Block.part data22_4 0 1726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2341 1638 (by decide +kernel)) (Block.ok.part holds22_4 0 1726 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 2896 1083) (Block.part data22_3 0 2341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2896 1083 (by decide +kernel)) (Block.ok.part holds22_3 0 2341 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 3318 661) (Block.part data22_2 0 2896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3318 661 (by decide +kernel)) (Block.ok.part holds22_2 0 2896 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3712 266) (Block.part data22_1 0 3318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3712 266 (by decide +kernel)) (Block.ok.part holds22_1 0 3318 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3712)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3712 (by decide +kernel))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.part data21_45 1864 2083)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_45 1864 2083 (by decide +kernel))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_44 3425 521) (Block.part data21_45 0 1864))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 3425 521 (by decide +kernel)) (Block.ok.part holds21_45 0 1864 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.part data21_44 848 2577)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_44 848 2577 (by decide +kernel))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_43 1887 2060) (Block.part data21_44 0 848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 1887 2060 (by decide +kernel)) (Block.ok.part holds21_44 0 848 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_42 2527 1419) (Block.part data21_43 0 1887))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 2527 1419 (by decide +kernel)) (Block.ok.part holds21_43 0 1887 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_41 2931 1016) (Block.part data21_42 0 2527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 2931 1016 (by decide +kernel)) (Block.ok.part holds21_42 0 2527 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_40 3422 524) (Block.part data21_41 0 2931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 3422 524 (by decide +kernel)) (Block.ok.part holds21_41 0 2931 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_39 3935 12) (Block.part data21_40 0 3422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 3935 12 (by decide +kernel)) (Block.ok.part holds21_40 0 3422 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.part data21_39 562 3373)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_39 562 3373 (by decide +kernel))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_38 1131 2815) (Block.part data21_39 0 562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 1131 2815 (by decide +kernel)) (Block.ok.part holds21_39 0 562 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_37 1879 2068) (Block.part data21_38 0 1131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 1879 2068 (by decide +kernel)) (Block.ok.part holds21_38 0 1131 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_36 2711 1235) (Block.part data21_37 0 1879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 2711 1235 (by decide +kernel)) (Block.ok.part holds21_37 0 1879 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_35 3639 308) (Block.part data21_36 0 2711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 3639 308 (by decide +kernel)) (Block.ok.part holds21_36 0 2711 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.part data21_35 394 3245)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_35 394 3245 (by decide +kernel))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_34 1061 2885) (Block.part data21_35 0 394))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 1061 2885 (by decide +kernel)) (Block.ok.part holds21_35 0 394 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_33 1814 2132) (Block.part data21_34 0 1061))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 1814 2132 (by decide +kernel)) (Block.ok.part holds21_34 0 1061 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_32 2618 1329) (Block.part data21_33 0 1814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 2618 1329 (by decide +kernel)) (Block.ok.part holds21_33 0 1814 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_31 3356 590) (Block.part data21_32 0 2618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 3356 590 (by decide +kernel)) (Block.ok.part holds21_32 0 2618 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.part data21_31 261 3095)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_31 261 3095 (by decide +kernel))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_30 1090 2857) (Block.part data21_31 0 261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 1090 2857 (by decide +kernel)) (Block.ok.part holds21_31 0 261 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_29 1769 2177) (Block.part data21_30 0 1090))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 1769 2177 (by decide +kernel)) (Block.ok.part holds21_30 0 1090 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_28 2499 1448) (Block.part data21_29 0 1769))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 2499 1448 (by decide +kernel)) (Block.ok.part holds21_29 0 1769 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_27 3292 654) (Block.part data21_28 0 2499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 3292 654 (by decide +kernel)) (Block.ok.part holds21_28 0 2499 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.part data21_27 1 3291)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_27 1 3291 (by decide +kernel))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_26 620 3327) (Block.part data21_27 0 1))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 620 3327 (by decide +kernel)) (Block.ok.part holds21_27 0 1 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_25 1181 2765) (Block.part data21_26 0 620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 1181 2765 (by decide +kernel)) (Block.ok.part holds21_26 0 620 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_24 1444 2503) (Block.part data21_25 0 1181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 1444 2503 (by decide +kernel)) (Block.ok.part holds21_25 0 1181 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_23 1933 2013) (Block.part data21_24 0 1444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 1933 2013 (by decide +kernel)) (Block.ok.part holds21_24 0 1444 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_22 2393 1553) (Block.part data21_23 0 1933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 2393 1553 (by decide +kernel)) (Block.ok.part holds21_23 0 1933 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_21 2823 1124) (Block.part data21_22 0 2393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 2823 1124 (by decide +kernel)) (Block.ok.part holds21_22 0 2393 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_20 2841 1105) (Block.part data21_21 0 2823))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 2841 1105 (by decide +kernel)) (Block.ok.part holds21_21 0 2823 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_19 2795 1152) (Block.part data21_20 0 2841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 2795 1152 (by decide +kernel)) (Block.ok.part holds21_20 0 2841 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_18 2656 1290) (Block.part data21_19 0 2795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 2656 1290 (by decide +kernel)) (Block.ok.part holds21_19 0 2795 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_17 2667 1280) (Block.part data21_18 0 2656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 2667 1280 (by decide +kernel)) (Block.ok.part holds21_18 0 2656 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_16 2641 1305) (Block.part data21_17 0 2667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 2641 1305 (by decide +kernel)) (Block.ok.part holds21_17 0 2667 (by decide +kernel)))
