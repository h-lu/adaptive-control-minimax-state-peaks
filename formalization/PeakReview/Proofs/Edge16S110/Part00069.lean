module

public import PeakReview.Proofs.Edge16S110.Part00062

/-! Terminal root 16. The kernel checks every transition on 167,927 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_35 : Block.ok 16 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_50 46 3969) (Block.part data17_51 0 2202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_50 46 3969 (by decide +kernel)) (Block.ok.part holds17_51 0 2202 (by decide +kernel)))

theorem holds16_34 : Block.ok 16 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_48 1826 2189) (Block.add data17_49 (Block.part data17_50 0 46)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_48 1826 2189 (by decide +kernel)) (Block.ok.add holds17_49 (Block.ok.part holds17_50 0 46 (by decide +kernel))))

theorem holds16_33 : Block.ok 16 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_46 3822 193) (Block.add data17_47 (Block.part data17_48 0 1826)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_46 3822 193 (by decide +kernel)) (Block.ok.add holds17_47 (Block.ok.part holds17_48 0 1826 (by decide +kernel))))

theorem holds16_32 : Block.ok 16 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_45 1789 2226) (Block.part data17_46 0 3822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_45 1789 2226 (by decide +kernel)) (Block.ok.part holds17_46 0 3822 (by decide +kernel)))

theorem holds16_31 : Block.ok 16 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_43 3881 134) (Block.add data17_44 (Block.part data17_45 0 1789)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_43 3881 134 (by decide +kernel)) (Block.ok.add holds17_44 (Block.ok.part holds17_45 0 1789 (by decide +kernel))))

theorem holds16_30 : Block.ok 16 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_42 1889 2126) (Block.part data17_43 0 3881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_42 1889 2126 (by decide +kernel)) (Block.ok.part holds17_43 0 3881 (by decide +kernel)))

theorem holds16_29 : Block.ok 16 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_40 3994 21) (Block.add data17_41 (Block.part data17_42 0 1889)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_40 3994 21 (by decide +kernel)) (Block.ok.add holds17_41 (Block.ok.part holds17_42 0 1889 (by decide +kernel))))

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_39 2038 1977) (Block.part data17_40 0 3994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 2038 1977 (by decide +kernel)) (Block.ok.part holds17_40 0 3994 (by decide +kernel)))

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_38 233 3782) (Block.part data17_39 0 2038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 233 3782 (by decide +kernel)) (Block.ok.part holds17_39 0 2038 (by decide +kernel)))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_36 2466 1549) (Block.add data17_37 (Block.part data17_38 0 233)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 2466 1549 (by decide +kernel)) (Block.ok.add holds17_37 (Block.ok.part holds17_38 0 233 (by decide +kernel))))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_35 555 3460) (Block.part data17_36 0 2466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 555 3460 (by decide +kernel)) (Block.ok.part holds17_36 0 2466 (by decide +kernel)))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_33 2779 1236) (Block.add data17_34 (Block.part data17_35 0 555)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 2779 1236 (by decide +kernel)) (Block.ok.add holds17_34 (Block.ok.part holds17_35 0 555 (by decide +kernel))))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_32 992 3023) (Block.part data17_33 0 2779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 992 3023 (by decide +kernel)) (Block.ok.part holds17_33 0 2779 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_30 3150 865) (Block.add data17_31 (Block.part data17_32 0 992)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 3150 865 (by decide +kernel)) (Block.ok.add holds17_31 (Block.ok.part holds17_32 0 992 (by decide +kernel))))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_29 1309 2706) (Block.part data17_30 0 3150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 1309 2706 (by decide +kernel)) (Block.ok.part holds17_30 0 3150 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_27 3514 501) (Block.add data17_28 (Block.part data17_29 0 1309)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 3514 501 (by decide +kernel)) (Block.ok.add holds17_28 (Block.ok.part holds17_29 0 1309 (by decide +kernel))))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_26 1683 2332) (Block.part data17_27 0 3514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 1683 2332 (by decide +kernel)) (Block.ok.part holds17_27 0 3514 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_24 3929 86) (Block.add data17_25 (Block.part data17_26 0 1683)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 3929 86 (by decide +kernel)) (Block.ok.add holds17_25 (Block.ok.part holds17_26 0 1683 (by decide +kernel))))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_23 2288 1727) (Block.part data17_24 0 3929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 2288 1727 (by decide +kernel)) (Block.ok.part holds17_24 0 3929 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_22 631 3384) (Block.part data17_23 0 2288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 631 3384 (by decide +kernel)) (Block.ok.part holds17_23 0 2288 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_20 3049 966) (Block.add data17_21 (Block.part data17_22 0 631)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 3049 966 (by decide +kernel)) (Block.ok.add holds17_21 (Block.ok.part holds17_22 0 631 (by decide +kernel))))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_19 1498 2517) (Block.part data17_20 0 3049))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 1498 2517 (by decide +kernel)) (Block.ok.part holds17_20 0 3049 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_17 3870 145) (Block.add data17_18 (Block.part data17_19 0 1498)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 3870 145 (by decide +kernel)) (Block.ok.add holds17_18 (Block.ok.part holds17_19 0 1498 (by decide +kernel))))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_16 2329 1686) (Block.part data17_17 0 3870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 2329 1686 (by decide +kernel)) (Block.ok.part holds17_17 0 3870 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_15 777 3238) (Block.part data17_16 0 2329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 777 3238 (by decide +kernel)) (Block.ok.part holds17_16 0 2329 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_13 3248 767) (Block.add data17_14 (Block.part data17_15 0 777)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 3248 767 (by decide +kernel)) (Block.ok.add holds17_14 (Block.ok.part holds17_15 0 777 (by decide +kernel))))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_12 1593 2422) (Block.part data17_13 0 3248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 1593 2422 (by decide +kernel)) (Block.ok.part holds17_13 0 3248 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_11 127 3888) (Block.part data17_12 0 1593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 127 3888 (by decide +kernel)) (Block.ok.part holds17_12 0 1593 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_9 2613 1401) (Block.add data17_10 (Block.part data17_11 0 127)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 2613 1401 (by decide +kernel)) (Block.ok.add holds17_10 (Block.ok.part holds17_11 0 127 (by decide +kernel))))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_8 1137 2878) (Block.part data17_9 0 2613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 1137 2878 (by decide +kernel)) (Block.ok.part holds17_9 0 2613 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 3805 210) (Block.add data17_7 (Block.part data17_8 0 1137)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 3805 210 (by decide +kernel)) (Block.ok.add holds17_7 (Block.ok.part holds17_8 0 1137 (by decide +kernel))))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 2304 1711) (Block.part data17_6 0 3805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 2304 1711 (by decide +kernel)) (Block.ok.part holds17_6 0 3805 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_4 772 3243) (Block.part data17_5 0 2304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 772 3243 (by decide +kernel)) (Block.ok.part holds17_5 0 2304 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 3278 737) (Block.add data17_3 (Block.part data17_4 0 772)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 3278 737 (by decide +kernel)) (Block.ok.add holds17_3 (Block.ok.part holds17_4 0 772 (by decide +kernel))))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1671 2344) (Block.part data17_2 0 3278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1671 2344 (by decide +kernel)) (Block.ok.part holds17_2 0 3278 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1671 (by decide +kernel)))

theorem holds15_38 : Block.ok 16 data15_38 :=
  Block.pass (b := (Block.add (Block.part data16_56 2140 1867) data16_57)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_56 2140 1867 (by decide +kernel)) holds16_57)

theorem holds15_37 : Block.ok 16 data15_37 :=
  Block.pass (b := (Block.add (Block.part data16_55 188 3819) (Block.part data16_56 0 2140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_55 188 3819 (by decide +kernel)) (Block.ok.part holds16_56 0 2140 (by decide +kernel)))

theorem holds15_36 : Block.ok 16 data15_36 :=
  Block.pass (b := (Block.add (Block.part data16_53 2337 1670) (Block.add data16_54 (Block.part data16_55 0 188)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_53 2337 1670 (by decide +kernel)) (Block.ok.add holds16_54 (Block.ok.part holds16_55 0 188 (by decide +kernel))))

theorem holds15_35 : Block.ok 16 data15_35 :=
  Block.pass (b := (Block.add (Block.part data16_52 334 3674) (Block.part data16_53 0 2337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_52 334 3674 (by decide +kernel)) (Block.ok.part holds16_53 0 2337 (by decide +kernel)))

theorem holds15_34 : Block.ok 16 data15_34 :=
  Block.pass (b := (Block.add (Block.part data16_50 2226 1781) (Block.add data16_51 (Block.part data16_52 0 334)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_50 2226 1781 (by decide +kernel)) (Block.ok.add holds16_51 (Block.ok.part holds16_52 0 334 (by decide +kernel))))

theorem holds15_33 : Block.ok 16 data15_33 :=
  Block.pass (b := (Block.add (Block.part data16_49 206 3801) (Block.part data16_50 0 2226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_49 206 3801 (by decide +kernel)) (Block.ok.part holds16_50 0 2226 (by decide +kernel)))
