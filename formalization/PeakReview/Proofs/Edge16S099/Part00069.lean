module

public import PeakReview.Proofs.Edge16S099.Part00062

/-! Terminal root 16. The kernel checks every transition on 167,498 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S099
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_27 1383 2524) (Block.part data19_28 0 2038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 1383 2524 (by decide +kernel)) (Block.ok.part holds19_28 0 2038 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_26 893 3013) (Block.part data19_27 0 1383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 893 3013 (by decide +kernel)) (Block.ok.part holds19_27 0 1383 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_25 430 3477) (Block.part data19_26 0 893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 430 3477 (by decide +kernel)) (Block.ok.part holds19_26 0 893 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_23 3880 27) (Block.add data19_24 (Block.part data19_25 0 430)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 3880 27 (by decide +kernel)) (Block.ok.add holds19_24 (Block.ok.part holds19_25 0 430 (by decide +kernel))))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_22 3363 544) (Block.part data19_23 0 3880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 3363 544 (by decide +kernel)) (Block.ok.part holds19_23 0 3880 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_21 2793 1113) (Block.part data19_22 0 3363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 2793 1113 (by decide +kernel)) (Block.ok.part holds19_22 0 3363 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_20 2289 1618) (Block.part data19_21 0 2793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 2289 1618 (by decide +kernel)) (Block.ok.part holds19_21 0 2793 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_19 1694 2213) (Block.part data19_20 0 2289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1694 2213 (by decide +kernel)) (Block.ok.part holds19_20 0 2289 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_18 1245 2662) (Block.part data19_19 0 1694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 1245 2662 (by decide +kernel)) (Block.ok.part holds19_19 0 1694 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_17 796 3111) (Block.part data19_18 0 1245))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 796 3111 (by decide +kernel)) (Block.ok.part holds19_18 0 1245 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_16 464 3442) (Block.part data19_17 0 796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 464 3442 (by decide +kernel)) (Block.ok.part holds19_17 0 796 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_15 299 3608) (Block.part data19_16 0 464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 299 3608 (by decide +kernel)) (Block.ok.part holds19_16 0 464 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_14 71 3836) (Block.part data19_15 0 299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 71 3836 (by decide +kernel)) (Block.ok.part holds19_15 0 299 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_13 18 3889) (Block.part data19_14 0 71))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 18 3889 (by decide +kernel)) (Block.ok.part holds19_14 0 71 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_11 3721 186) (Block.add data19_12 (Block.part data19_13 0 18)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 3721 186 (by decide +kernel)) (Block.ok.add holds19_12 (Block.ok.part holds19_13 0 18 (by decide +kernel))))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_10 3655 251) (Block.part data19_11 0 3721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 3655 251 (by decide +kernel)) (Block.ok.part holds19_11 0 3721 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_9 3554 353) (Block.part data19_10 0 3655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 3554 353 (by decide +kernel)) (Block.ok.part holds19_10 0 3655 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_8 3460 447) (Block.part data19_9 0 3554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3460 447 (by decide +kernel)) (Block.ok.part holds19_9 0 3554 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_7 3486 421) (Block.part data19_8 0 3460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3486 421 (by decide +kernel)) (Block.ok.part holds19_8 0 3460 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_6 3559 348) (Block.part data19_7 0 3486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3559 348 (by decide +kernel)) (Block.ok.part holds19_7 0 3486 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_5 3685 221) (Block.part data19_6 0 3559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3685 221 (by decide +kernel)) (Block.ok.part holds19_6 0 3559 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 3696 211) (Block.part data19_5 0 3685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3696 211 (by decide +kernel)) (Block.ok.part holds19_5 0 3685 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 3709 198) (Block.part data19_4 0 3696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3709 198 (by decide +kernel)) (Block.ok.part holds19_4 0 3696 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 3855 52) (Block.part data19_3 0 3709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3855 52 (by decide +kernel)) (Block.ok.part holds19_3 0 3709 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.part data19_2 25 3830)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_2 25 3830 (by decide +kernel))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3862 44) (Block.add data19_1 (Block.part data19_2 0 25)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3862 44 (by decide +kernel)) (Block.ok.add holds19_1 (Block.ok.part holds19_2 0 25 (by decide +kernel))))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3862)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3862 (by decide +kernel))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_28 3097 874) data18_29)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 3097 874 (by decide +kernel)) holds18_29)

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_27 2217 1754) (Block.part data18_28 0 3097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 2217 1754 (by decide +kernel)) (Block.ok.part holds18_28 0 3097 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_26 1232 2739) (Block.part data18_27 0 2217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 1232 2739 (by decide +kernel)) (Block.ok.part holds18_27 0 2217 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_25 295 3677) (Block.part data18_26 0 1232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 295 3677 (by decide +kernel)) (Block.ok.part holds18_26 0 1232 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_23 3291 680) (Block.add data18_24 (Block.part data18_25 0 295)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 3291 680 (by decide +kernel)) (Block.ok.add holds18_24 (Block.ok.part holds18_25 0 295 (by decide +kernel))))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_22 2362 1609) (Block.part data18_23 0 3291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 2362 1609 (by decide +kernel)) (Block.ok.part holds18_23 0 3291 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_21 1422 2550) (Block.part data18_22 0 2362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 1422 2550 (by decide +kernel)) (Block.ok.part holds18_22 0 2362 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_20 406 3565) (Block.part data18_21 0 1422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 406 3565 (by decide +kernel)) (Block.ok.part holds18_21 0 1422 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_18 3375 596) (Block.add data18_19 (Block.part data18_20 0 406)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 3375 596 (by decide +kernel)) (Block.ok.add holds18_19 (Block.ok.part holds18_20 0 406 (by decide +kernel))))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_17 2465 1507) (Block.part data18_18 0 3375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2465 1507 (by decide +kernel)) (Block.ok.part holds18_18 0 3375 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_16 1626 2345) (Block.part data18_17 0 2465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 1626 2345 (by decide +kernel)) (Block.ok.part holds18_17 0 2465 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_15 916 3055) (Block.part data18_16 0 1626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 916 3055 (by decide +kernel)) (Block.ok.part holds18_16 0 1626 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_14 281 3690) (Block.part data18_15 0 916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 281 3690 (by decide +kernel)) (Block.ok.part holds18_15 0 916 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_12 3776 196) (Block.add data18_13 (Block.part data18_14 0 281)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 3776 196 (by decide +kernel)) (Block.ok.add holds18_13 (Block.ok.part holds18_14 0 281 (by decide +kernel))))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_11 3239 732) (Block.part data18_12 0 3776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 3239 732 (by decide +kernel)) (Block.ok.part holds18_12 0 3776 (by decide +kernel)))
