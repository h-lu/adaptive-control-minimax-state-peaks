module

public import PeakReview.Proofs.Edge16S105S000.Part00003
public import PeakReview.Proofs.Edge16S105S001.Part00003
public import PeakReview.Proofs.Edge16S105S002.Part00003
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S105.Data

/-! Terminal root 16. The kernel checks every transition on 166,887 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S105
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds27_39 : Block.ok 16 data27_39 :=
  Block.pass (b := (Block.part Edge16S105S002.data0_10 874 2975)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S105S002.holds0_10 874 2975 (by decide +kernel))

theorem holds27_38 : Block.ok 16 data27_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S002.data0_9 1854 1994) (Block.part Edge16S105S002.data0_10 0 874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S002.holds0_9 1854 1994 (by decide +kernel)) (Block.ok.part Edge16S105S002.holds0_10 0 874 (by decide +kernel)))

theorem holds27_37 : Block.ok 16 data27_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S002.data0_8 2523 1326) (Block.part Edge16S105S002.data0_9 0 1854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S002.holds0_8 2523 1326 (by decide +kernel)) (Block.ok.part Edge16S105S002.holds0_9 0 1854 (by decide +kernel)))

theorem holds27_36 : Block.ok 16 data27_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S002.data0_7 3263 585) (Block.part Edge16S105S002.data0_8 0 2523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S002.holds0_7 3263 585 (by decide +kernel)) (Block.ok.part Edge16S105S002.holds0_8 0 2523 (by decide +kernel)))

theorem holds27_35 : Block.ok 16 data27_35 :=
  Block.pass (b := (Block.part Edge16S105S002.data0_7 376 2887)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S105S002.holds0_7 376 2887 (by decide +kernel))

theorem holds27_34 : Block.ok 16 data27_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S002.data0_6 1131 2717) (Block.part Edge16S105S002.data0_7 0 376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S002.holds0_6 1131 2717 (by decide +kernel)) (Block.ok.part Edge16S105S002.holds0_7 0 376 (by decide +kernel)))

theorem holds27_33 : Block.ok 16 data27_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S002.data0_5 1669 2180) (Block.part Edge16S105S002.data0_6 0 1131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S002.holds0_5 1669 2180 (by decide +kernel)) (Block.ok.part Edge16S105S002.holds0_6 0 1131 (by decide +kernel)))

theorem holds27_32 : Block.ok 16 data27_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S002.data0_4 2413 1435) (Block.part Edge16S105S002.data0_5 0 1669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S002.holds0_4 2413 1435 (by decide +kernel)) (Block.ok.part Edge16S105S002.holds0_5 0 1669 (by decide +kernel)))

theorem holds27_31 : Block.ok 16 data27_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S002.data0_3 3173 675) (Block.part Edge16S105S002.data0_4 0 2413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S002.holds0_3 3173 675 (by decide +kernel)) (Block.ok.part Edge16S105S002.holds0_4 0 2413 (by decide +kernel)))

theorem holds27_30 : Block.ok 16 data27_30 :=
  Block.pass (b := (Block.part Edge16S105S002.data0_3 350 2823)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S105S002.holds0_3 350 2823 (by decide +kernel))

theorem holds27_29 : Block.ok 16 data27_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S002.data0_2 1376 2473) (Block.part Edge16S105S002.data0_3 0 350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S002.holds0_2 1376 2473 (by decide +kernel)) (Block.ok.part Edge16S105S002.holds0_3 0 350 (by decide +kernel)))

theorem holds27_28 : Block.ok 16 data27_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S002.data0_1 2258 1590) (Block.part Edge16S105S002.data0_2 0 1376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S002.holds0_1 2258 1590 (by decide +kernel)) (Block.ok.part Edge16S105S002.holds0_2 0 1376 (by decide +kernel)))

theorem holds27_27 : Block.ok 16 data27_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S002.data0_0 3094 754) (Block.part Edge16S105S002.data0_1 0 2258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S002.holds0_0 3094 754 (by decide +kernel)) (Block.ok.part Edge16S105S002.holds0_1 0 2258 (by decide +kernel)))

theorem holds27_26 : Block.ok 16 data27_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S001.data0_10 3729 120) (Block.part Edge16S105S002.data0_0 0 3094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S001.holds0_10 3729 120 (by decide +kernel)) (Block.ok.part Edge16S105S002.holds0_0 0 3094 (by decide +kernel)))

theorem holds27_25 : Block.ok 16 data27_25 :=
  Block.pass (b := (Block.part Edge16S105S001.data0_10 349 3380)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S105S001.holds0_10 349 3380 (by decide +kernel))

theorem holds27_24 : Block.ok 16 data27_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S001.data0_9 1026 2822) (Block.part Edge16S105S001.data0_10 0 349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S001.holds0_9 1026 2822 (by decide +kernel)) (Block.ok.part Edge16S105S001.holds0_10 0 349 (by decide +kernel)))

theorem holds27_23 : Block.ok 16 data27_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S001.data0_8 1821 2027) (Block.part Edge16S105S001.data0_9 0 1026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S001.holds0_8 1821 2027 (by decide +kernel)) (Block.ok.part Edge16S105S001.holds0_9 0 1026 (by decide +kernel)))

theorem holds27_22 : Block.ok 16 data27_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S001.data0_7 2487 1362) (Block.part Edge16S105S001.data0_8 0 1821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S001.holds0_7 2487 1362 (by decide +kernel)) (Block.ok.part Edge16S105S001.holds0_8 0 1821 (by decide +kernel)))

theorem holds27_21 : Block.ok 16 data27_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S001.data0_6 3016 832) (Block.part Edge16S105S001.data0_7 0 2487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S001.holds0_6 3016 832 (by decide +kernel)) (Block.ok.part Edge16S105S001.holds0_7 0 2487 (by decide +kernel)))

theorem holds27_20 : Block.ok 16 data27_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S001.data0_5 3372 476) (Block.part Edge16S105S001.data0_6 0 3016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S001.holds0_5 3372 476 (by decide +kernel)) (Block.ok.part Edge16S105S001.holds0_6 0 3016 (by decide +kernel)))

theorem holds27_19 : Block.ok 16 data27_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S001.data0_4 3768 80) (Block.part Edge16S105S001.data0_5 0 3372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S001.holds0_4 3768 80 (by decide +kernel)) (Block.ok.part Edge16S105S001.holds0_5 0 3372 (by decide +kernel)))

theorem holds27_18 : Block.ok 16 data27_18 :=
  Block.pass (b := (Block.part Edge16S105S001.data0_4 405 3363)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S105S001.holds0_4 405 3363 (by decide +kernel))

theorem holds27_17 : Block.ok 16 data27_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S001.data0_3 983 2866) (Block.part Edge16S105S001.data0_4 0 405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S001.holds0_3 983 2866 (by decide +kernel)) (Block.ok.part Edge16S105S001.holds0_4 0 405 (by decide +kernel)))

theorem holds27_16 : Block.ok 16 data27_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S001.data0_2 1591 2257) (Block.part Edge16S105S001.data0_3 0 983))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S001.holds0_2 1591 2257 (by decide +kernel)) (Block.ok.part Edge16S105S001.holds0_3 0 983 (by decide +kernel)))

theorem holds27_15 : Block.ok 16 data27_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S001.data0_1 1973 1875) (Block.part Edge16S105S001.data0_2 0 1591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S001.holds0_1 1973 1875 (by decide +kernel)) (Block.ok.part Edge16S105S001.holds0_2 0 1591 (by decide +kernel)))

theorem holds27_14 : Block.ok 16 data27_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S001.data0_0 2466 1382) (Block.part Edge16S105S001.data0_1 0 1973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S001.holds0_0 2466 1382 (by decide +kernel)) (Block.ok.part Edge16S105S001.holds0_1 0 1973 (by decide +kernel)))

theorem holds27_13 : Block.ok 16 data27_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S000.data0_10 2876 973) (Block.part Edge16S105S001.data0_0 0 2466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S000.holds0_10 2876 973 (by decide +kernel)) (Block.ok.part Edge16S105S001.holds0_0 0 2466 (by decide +kernel)))

theorem holds27_12 : Block.ok 16 data27_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S000.data0_9 3482 366) (Block.part Edge16S105S000.data0_10 0 2876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S000.holds0_9 3482 366 (by decide +kernel)) (Block.ok.part Edge16S105S000.holds0_10 0 2876 (by decide +kernel)))

theorem holds27_11 : Block.ok 16 data27_11 :=
  Block.pass (b := (Block.part Edge16S105S000.data0_9 171 3311)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S105S000.holds0_9 171 3311 (by decide +kernel))

theorem holds27_10 : Block.ok 16 data27_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S000.data0_8 777 3071) (Block.part Edge16S105S000.data0_9 0 171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S000.holds0_8 777 3071 (by decide +kernel)) (Block.ok.part Edge16S105S000.holds0_9 0 171 (by decide +kernel)))

theorem holds27_9 : Block.ok 16 data27_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S000.data0_7 1458 2391) (Block.part Edge16S105S000.data0_8 0 777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S000.holds0_7 1458 2391 (by decide +kernel)) (Block.ok.part Edge16S105S000.holds0_8 0 777 (by decide +kernel)))

theorem holds27_8 : Block.ok 16 data27_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S000.data0_6 2032 1816) (Block.part Edge16S105S000.data0_7 0 1458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S000.holds0_6 2032 1816 (by decide +kernel)) (Block.ok.part Edge16S105S000.holds0_7 0 1458 (by decide +kernel)))

theorem holds27_7 : Block.ok 16 data27_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S000.data0_5 2619 1229) (Block.part Edge16S105S000.data0_6 0 2032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S000.holds0_5 2619 1229 (by decide +kernel)) (Block.ok.part Edge16S105S000.holds0_6 0 2032 (by decide +kernel)))

theorem holds27_6 : Block.ok 16 data27_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S000.data0_4 3226 622) (Block.part Edge16S105S000.data0_5 0 2619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S000.holds0_4 3226 622 (by decide +kernel)) (Block.ok.part Edge16S105S000.holds0_5 0 2619 (by decide +kernel)))

theorem holds27_5 : Block.ok 16 data27_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S000.data0_3 3830 19) (Block.part Edge16S105S000.data0_4 0 3226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S000.holds0_3 3830 19 (by decide +kernel)) (Block.ok.part Edge16S105S000.holds0_4 0 3226 (by decide +kernel)))

theorem holds27_4 : Block.ok 16 data27_4 :=
  Block.pass (b := (Block.part Edge16S105S000.data0_3 725 3105)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S105S000.holds0_3 725 3105 (by decide +kernel))

theorem holds27_3 : Block.ok 16 data27_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S000.data0_2 1329 2519) (Block.part Edge16S105S000.data0_3 0 725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S000.holds0_2 1329 2519 (by decide +kernel)) (Block.ok.part Edge16S105S000.holds0_3 0 725 (by decide +kernel)))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S000.data0_1 2164 1684) (Block.part Edge16S105S000.data0_2 0 1329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S000.holds0_1 2164 1684 (by decide +kernel)) (Block.ok.part Edge16S105S000.holds0_2 0 1329 (by decide +kernel)))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S105S000.data0_0 2902 946) (Block.part Edge16S105S000.data0_1 0 2164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S105S000.holds0_0 2902 946 (by decide +kernel)) (Block.ok.part Edge16S105S000.holds0_1 0 2164 (by decide +kernel)))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part Edge16S105S000.data0_0 0 2902)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S105S000.holds0_0 0 2902 (by decide +kernel))

theorem holds26_39 : Block.ok 16 data26_39 :=
  Block.pass (b := (Block.part data27_39 353 3620)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_39 353 3620 (by decide +kernel))

theorem holds26_38 : Block.ok 16 data26_38 :=
  Block.pass (b := (Block.add (Block.part data27_38 894 3079) (Block.part data27_39 0 353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_38 894 3079 (by decide +kernel)) (Block.ok.part holds27_39 0 353 (by decide +kernel)))
