module

public import PeakReview.Proofs.Edge20S007.Part00034

/-! Terminal root 20. The kernel checks every transition on 166,403 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 3687 322) (Block.part data19_2 0 3610))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3687 322 (by decide +kernel)) (Block.ok.part holds19_2 0 3610 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3794 215) (Block.part data19_1 0 3687))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3794 215 (by decide +kernel)) (Block.ok.part holds19_1 0 3687 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3794)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3794 (by decide +kernel))

theorem holds17_26 : Block.ok 20 data17_26 :=
  Block.pass (b := (Block.part data18_25 209 3677)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_25 209 3677 (by decide +kernel))

theorem holds17_25 : Block.ok 20 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_24 603 3283) (Block.part data18_25 0 209))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 603 3283 (by decide +kernel)) (Block.ok.part holds18_25 0 209 (by decide +kernel)))

theorem holds17_24 : Block.ok 20 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_23 1016 2869) (Block.part data18_24 0 603))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 1016 2869 (by decide +kernel)) (Block.ok.part holds18_24 0 603 (by decide +kernel)))

theorem holds17_23 : Block.ok 20 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_22 1291 2595) (Block.part data18_23 0 1016))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 1291 2595 (by decide +kernel)) (Block.ok.part holds18_23 0 1016 (by decide +kernel)))

theorem holds17_22 : Block.ok 20 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_21 1473 2413) (Block.part data18_22 0 1291))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 1473 2413 (by decide +kernel)) (Block.ok.part holds18_22 0 1291 (by decide +kernel)))

theorem holds17_21 : Block.ok 20 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_20 1619 2266) (Block.part data18_21 0 1473))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 1619 2266 (by decide +kernel)) (Block.ok.part holds18_21 0 1473 (by decide +kernel)))

theorem holds17_20 : Block.ok 20 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_19 1822 2064) (Block.part data18_20 0 1619))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 1822 2064 (by decide +kernel)) (Block.ok.part holds18_20 0 1619 (by decide +kernel)))

theorem holds17_19 : Block.ok 20 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_18 1951 1934) (Block.part data18_19 0 1822))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 1951 1934 (by decide +kernel)) (Block.ok.part holds18_19 0 1822 (by decide +kernel)))

theorem holds17_18 : Block.ok 20 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_17 2129 1757) (Block.part data18_18 0 1951))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2129 1757 (by decide +kernel)) (Block.ok.part holds18_18 0 1951 (by decide +kernel)))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_16 2395 1491) (Block.part data18_17 0 2129))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 2395 1491 (by decide +kernel)) (Block.ok.part holds18_17 0 2129 (by decide +kernel)))

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_15 2645 1240) (Block.part data18_16 0 2395))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 2645 1240 (by decide +kernel)) (Block.ok.part holds18_16 0 2395 (by decide +kernel)))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_14 2925 961) (Block.part data18_15 0 2645))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 2925 961 (by decide +kernel)) (Block.ok.part holds18_15 0 2645 (by decide +kernel)))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_13 3167 718) (Block.part data18_14 0 2925))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3167 718 (by decide +kernel)) (Block.ok.part holds18_14 0 2925 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_12 3307 579) (Block.part data18_13 0 3167))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 3307 579 (by decide +kernel)) (Block.ok.part holds18_13 0 3167 (by decide +kernel)))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_11 3396 490) (Block.part data18_12 0 3307))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 3396 490 (by decide +kernel)) (Block.ok.part holds18_12 0 3307 (by decide +kernel)))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_10 3579 306) (Block.part data18_11 0 3396))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 3579 306 (by decide +kernel)) (Block.ok.part holds18_11 0 3396 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_9 3678 208) (Block.part data18_10 0 3579))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3678 208 (by decide +kernel)) (Block.ok.part holds18_10 0 3579 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_8 3622 264) (Block.part data18_9 0 3678))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 3622 264 (by decide +kernel)) (Block.ok.part holds18_9 0 3678 (by decide +kernel)))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_7 3756 129) (Block.part data18_8 0 3622))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 3756 129 (by decide +kernel)) (Block.ok.part holds18_8 0 3622 (by decide +kernel)))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 3764 122) (Block.part data18_7 0 3756))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 3764 122 (by decide +kernel)) (Block.ok.part holds18_7 0 3756 (by decide +kernel)))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 3659 226) (Block.part data18_6 0 3764))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 3659 226 (by decide +kernel)) (Block.ok.part holds18_6 0 3764 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 3586 300) (Block.part data18_5 0 3659))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3586 300 (by decide +kernel)) (Block.ok.part holds18_5 0 3659 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 3571 315) (Block.part data18_4 0 3586))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3571 315 (by decide +kernel)) (Block.ok.part holds18_4 0 3586 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 3579 306) (Block.part data18_3 0 3571))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 3579 306 (by decide +kernel)) (Block.ok.part holds18_3 0 3571 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 3697 189) (Block.part data18_2 0 3579))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 3697 189 (by decide +kernel)) (Block.ok.part holds18_2 0 3579 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3774 111) (Block.part data18_1 0 3697))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3774 111 (by decide +kernel)) (Block.ok.part holds18_1 0 3697 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3774)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3774 (by decide +kernel))

theorem holds16_24 : Block.ok 20 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_25 3764 190) data17_26)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 3764 190 (by decide +kernel)) holds17_26)

theorem holds16_23 : Block.ok 20 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_24 3790 164) (Block.part data17_25 0 3764))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 3790 164 (by decide +kernel)) (Block.ok.part holds17_25 0 3764 (by decide +kernel)))

theorem holds16_22 : Block.ok 20 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_23 3805 149) (Block.part data17_24 0 3790))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 3805 149 (by decide +kernel)) (Block.ok.part holds17_24 0 3790 (by decide +kernel)))

theorem holds16_21 : Block.ok 20 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_22 3713 241) (Block.part data17_23 0 3805))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 3713 241 (by decide +kernel)) (Block.ok.part holds17_23 0 3805 (by decide +kernel)))

theorem holds16_20 : Block.ok 20 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_21 3603 351) (Block.part data17_22 0 3713))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 3603 351 (by decide +kernel)) (Block.ok.part holds17_22 0 3713 (by decide +kernel)))

theorem holds16_19 : Block.ok 20 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_20 3445 508) (Block.part data17_21 0 3603))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 3445 508 (by decide +kernel)) (Block.ok.part holds17_21 0 3603 (by decide +kernel)))

theorem holds16_18 : Block.ok 20 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_19 3148 806) (Block.part data17_20 0 3445))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 3148 806 (by decide +kernel)) (Block.ok.part holds17_20 0 3445 (by decide +kernel)))

theorem holds16_17 : Block.ok 20 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_18 2823 1131) (Block.part data17_19 0 3148))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 2823 1131 (by decide +kernel)) (Block.ok.part holds17_19 0 3148 (by decide +kernel)))

theorem holds16_16 : Block.ok 20 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_17 2446 1508) (Block.part data17_18 0 2823))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 2446 1508 (by decide +kernel)) (Block.ok.part holds17_18 0 2823 (by decide +kernel)))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_16 1974 1980) (Block.part data17_17 0 2446))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 1974 1980 (by decide +kernel)) (Block.ok.part holds17_17 0 2446 (by decide +kernel)))

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_15 1656 2298) (Block.part data17_16 0 1974))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 1656 2298 (by decide +kernel)) (Block.ok.part holds17_16 0 1974 (by decide +kernel)))

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_14 1374 2580) (Block.part data17_15 0 1656))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 1374 2580 (by decide +kernel)) (Block.ok.part holds17_15 0 1656 (by decide +kernel)))
