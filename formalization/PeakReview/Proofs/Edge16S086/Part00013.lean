module

public import PeakReview.Proofs.Edge16S086.Part00006

/-! Terminal root 16. The kernel checks every transition on 167,793 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S002.data0_7 1589 2174) (Block.part Edge16S086S002.data0_8 0 1145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S002.holds0_7 1589 2174 (by decide +kernel)) (Block.ok.part Edge16S086S002.holds0_8 0 1145 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S002.data0_6 2055 1708) (Block.part Edge16S086S002.data0_7 0 1589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S002.holds0_6 2055 1708 (by decide +kernel)) (Block.ok.part Edge16S086S002.holds0_7 0 1589 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S002.data0_5 2383 1380) (Block.part Edge16S086S002.data0_6 0 2055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S002.holds0_5 2383 1380 (by decide +kernel)) (Block.ok.part Edge16S086S002.holds0_6 0 2055 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S002.data0_4 2560 1203) (Block.part Edge16S086S002.data0_5 0 2383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S002.holds0_4 2560 1203 (by decide +kernel)) (Block.ok.part Edge16S086S002.holds0_5 0 2383 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S002.data0_3 2641 1122) (Block.part Edge16S086S002.data0_4 0 2560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S002.holds0_3 2641 1122 (by decide +kernel)) (Block.ok.part Edge16S086S002.holds0_4 0 2560 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S002.data0_2 2575 1188) (Block.part Edge16S086S002.data0_3 0 2641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S002.holds0_2 2575 1188 (by decide +kernel)) (Block.ok.part Edge16S086S002.holds0_3 0 2641 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S002.data0_1 2462 1301) (Block.part Edge16S086S002.data0_2 0 2575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S002.holds0_1 2462 1301 (by decide +kernel)) (Block.ok.part Edge16S086S002.holds0_2 0 2575 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S002.data0_0 2347 1415) (Block.part Edge16S086S002.data0_1 0 2462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S002.holds0_0 2347 1415 (by decide +kernel)) (Block.ok.part Edge16S086S002.holds0_1 0 2462 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S001.data0_11 2299 1464) (Block.part Edge16S086S002.data0_0 0 2347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S001.holds0_11 2299 1464 (by decide +kernel)) (Block.ok.part Edge16S086S002.holds0_0 0 2347 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S001.data0_10 2266 1497) (Block.part Edge16S086S001.data0_11 0 2299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S001.holds0_10 2266 1497 (by decide +kernel)) (Block.ok.part Edge16S086S001.holds0_11 0 2299 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S001.data0_9 2161 1602) (Block.part Edge16S086S001.data0_10 0 2266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S001.holds0_9 2161 1602 (by decide +kernel)) (Block.ok.part Edge16S086S001.holds0_10 0 2266 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S001.data0_8 2043 1720) (Block.part Edge16S086S001.data0_9 0 2161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S001.holds0_8 2043 1720 (by decide +kernel)) (Block.ok.part Edge16S086S001.holds0_9 0 2161 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S001.data0_7 2202 1561) (Block.part Edge16S086S001.data0_8 0 2043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S001.holds0_7 2202 1561 (by decide +kernel)) (Block.ok.part Edge16S086S001.holds0_8 0 2043 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S001.data0_6 2442 1321) (Block.part Edge16S086S001.data0_7 0 2202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S001.holds0_6 2442 1321 (by decide +kernel)) (Block.ok.part Edge16S086S001.holds0_7 0 2202 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S001.data0_5 2694 1069) (Block.part Edge16S086S001.data0_6 0 2442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S001.holds0_5 2694 1069 (by decide +kernel)) (Block.ok.part Edge16S086S001.holds0_6 0 2442 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S001.data0_4 2966 797) (Block.part Edge16S086S001.data0_5 0 2694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S001.holds0_4 2966 797 (by decide +kernel)) (Block.ok.part Edge16S086S001.holds0_5 0 2694 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S001.data0_3 3107 656) (Block.part Edge16S086S001.data0_4 0 2966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S001.holds0_3 3107 656 (by decide +kernel)) (Block.ok.part Edge16S086S001.holds0_4 0 2966 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S001.data0_2 3266 497) (Block.part Edge16S086S001.data0_3 0 3107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S001.holds0_2 3266 497 (by decide +kernel)) (Block.ok.part Edge16S086S001.holds0_3 0 3107 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S001.data0_1 3360 403) (Block.part Edge16S086S001.data0_2 0 3266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S001.holds0_1 3360 403 (by decide +kernel)) (Block.ok.part Edge16S086S001.holds0_2 0 3266 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S001.data0_0 3519 243) (Block.part Edge16S086S001.data0_1 0 3360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S001.holds0_0 3519 243 (by decide +kernel)) (Block.ok.part Edge16S086S001.holds0_1 0 3360 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S000.data0_11 3725 38) (Block.part Edge16S086S001.data0_0 0 3519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S000.holds0_11 3725 38 (by decide +kernel)) (Block.ok.part Edge16S086S001.holds0_0 0 3519 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.part Edge16S086S000.data0_11 143 3582)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S086S000.holds0_11 143 3582 (by decide +kernel))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S000.data0_10 320 3443) (Block.part Edge16S086S000.data0_11 0 143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S000.holds0_10 320 3443 (by decide +kernel)) (Block.ok.part Edge16S086S000.holds0_11 0 143 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S000.data0_9 538 3225) (Block.part Edge16S086S000.data0_10 0 320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S000.holds0_9 538 3225 (by decide +kernel)) (Block.ok.part Edge16S086S000.holds0_10 0 320 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S000.data0_8 773 2990) (Block.part Edge16S086S000.data0_9 0 538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S000.holds0_8 773 2990 (by decide +kernel)) (Block.ok.part Edge16S086S000.holds0_9 0 538 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S000.data0_7 903 2860) (Block.part Edge16S086S000.data0_8 0 773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S000.holds0_7 903 2860 (by decide +kernel)) (Block.ok.part Edge16S086S000.holds0_8 0 773 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S000.data0_6 1205 2557) (Block.part Edge16S086S000.data0_7 0 903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S000.holds0_6 1205 2557 (by decide +kernel)) (Block.ok.part Edge16S086S000.holds0_7 0 903 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S000.data0_5 1486 2277) (Block.part Edge16S086S000.data0_6 0 1205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S000.holds0_5 1486 2277 (by decide +kernel)) (Block.ok.part Edge16S086S000.holds0_6 0 1205 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S000.data0_4 1831 1932) (Block.part Edge16S086S000.data0_5 0 1486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S000.holds0_4 1831 1932 (by decide +kernel)) (Block.ok.part Edge16S086S000.holds0_5 0 1486 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S000.data0_3 2065 1698) (Block.part Edge16S086S000.data0_4 0 1831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S000.holds0_3 2065 1698 (by decide +kernel)) (Block.ok.part Edge16S086S000.holds0_4 0 1831 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S000.data0_2 2454 1309) (Block.part Edge16S086S000.data0_3 0 2065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S000.holds0_2 2454 1309 (by decide +kernel)) (Block.ok.part Edge16S086S000.holds0_3 0 2065 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S000.data0_1 2896 867) (Block.part Edge16S086S000.data0_2 0 2454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S000.holds0_1 2896 867 (by decide +kernel)) (Block.ok.part Edge16S086S000.holds0_2 0 2454 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S000.data0_0 3334 428) (Block.part Edge16S086S000.data0_1 0 2896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S000.holds0_0 3334 428 (by decide +kernel)) (Block.ok.part Edge16S086S000.holds0_1 0 2896 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part Edge16S086S000.data0_0 0 3334)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S086S000.holds0_0 0 3334 (by decide +kernel))

theorem holds20_84 : Block.ok 16 data20_84 :=
  Block.pass (b := (Block.part data21_75 946 3045)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_75 946 3045 (by decide +kernel))

theorem holds20_83 : Block.ok 16 data20_83 :=
  Block.pass (b := (Block.add (Block.part data21_74 1639 2352) (Block.part data21_75 0 946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_74 1639 2352 (by decide +kernel)) (Block.ok.part holds21_75 0 946 (by decide +kernel)))

theorem holds20_82 : Block.ok 16 data20_82 :=
  Block.pass (b := (Block.add (Block.part data21_73 2142 1848) (Block.part data21_74 0 1639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_73 2142 1848 (by decide +kernel)) (Block.ok.part holds21_74 0 1639 (by decide +kernel)))

theorem holds20_81 : Block.ok 16 data20_81 :=
  Block.pass (b := (Block.add (Block.part data21_72 2600 1391) (Block.part data21_73 0 2142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_72 2600 1391 (by decide +kernel)) (Block.ok.part holds21_73 0 2142 (by decide +kernel)))

theorem holds20_80 : Block.ok 16 data20_80 :=
  Block.pass (b := (Block.add (Block.part data21_71 3141 849) (Block.part data21_72 0 2600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_71 3141 849 (by decide +kernel)) (Block.ok.part holds21_72 0 2600 (by decide +kernel)))

theorem holds20_79 : Block.ok 16 data20_79 :=
  Block.pass (b := (Block.add (Block.part data21_70 3742 249) (Block.part data21_71 0 3141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_70 3742 249 (by decide +kernel)) (Block.ok.part holds21_71 0 3141 (by decide +kernel)))

theorem holds20_78 : Block.ok 16 data20_78 :=
  Block.pass (b := (Block.part data21_70 29 3713)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_70 29 3713 (by decide +kernel))

theorem holds20_77 : Block.ok 16 data20_77 :=
  Block.pass (b := (Block.add (Block.part data21_69 342 3648) (Block.part data21_70 0 29))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_69 342 3648 (by decide +kernel)) (Block.ok.part holds21_70 0 29 (by decide +kernel)))
