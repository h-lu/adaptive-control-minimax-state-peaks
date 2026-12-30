module

public import PeakReview.Proofs.Face17.Part00034

/-! Terminal root 17. The kernel checks every transition on 147,615 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face17
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds28_22 : Block.ok 17 data28_22 :=
  Block.pass (b := (Block.add (Block.part data29_19 1002 2551) (Block.part data29_20 0 882))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_19 1002 2551 (by decide +kernel)) (Block.ok.part holds29_20 0 882 (by decide +kernel)))

theorem holds28_21 : Block.ok 17 data28_21 :=
  Block.pass (b := (Block.add (Block.part data29_18 882 2672) (Block.part data29_19 0 1002))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_18 882 2672 (by decide +kernel)) (Block.ok.part holds29_19 0 1002 (by decide +kernel)))

theorem holds28_20 : Block.ok 17 data28_20 :=
  Block.pass (b := (Block.add (Block.part data29_17 737 2817) (Block.part data29_18 0 882))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_17 737 2817 (by decide +kernel)) (Block.ok.part holds29_18 0 882 (by decide +kernel)))

theorem holds28_19 : Block.ok 17 data28_19 :=
  Block.pass (b := (Block.add (Block.part data29_16 736 2817) (Block.part data29_17 0 737))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_16 736 2817 (by decide +kernel)) (Block.ok.part holds29_17 0 737 (by decide +kernel)))

theorem holds28_18 : Block.ok 17 data28_18 :=
  Block.pass (b := (Block.add (Block.part data29_15 544 3010) (Block.part data29_16 0 736))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_15 544 3010 (by decide +kernel)) (Block.ok.part holds29_16 0 736 (by decide +kernel)))

theorem holds28_17 : Block.ok 17 data28_17 :=
  Block.pass (b := (Block.add (Block.part data29_14 699 2855) (Block.part data29_15 0 544))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_14 699 2855 (by decide +kernel)) (Block.ok.part holds29_15 0 544 (by decide +kernel)))

theorem holds28_16 : Block.ok 17 data28_16 :=
  Block.pass (b := (Block.add (Block.part data29_13 1283 2271) (Block.part data29_14 0 699))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_13 1283 2271 (by decide +kernel)) (Block.ok.part holds29_14 0 699 (by decide +kernel)))

theorem holds28_15 : Block.ok 17 data28_15 :=
  Block.pass (b := (Block.add (Block.part data29_12 2179 1374) (Block.part data29_13 0 1283))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_12 2179 1374 (by decide +kernel)) (Block.ok.part holds29_13 0 1283 (by decide +kernel)))

theorem holds28_14 : Block.ok 17 data28_14 :=
  Block.pass (b := (Block.add (Block.part data29_11 2910 644) (Block.part data29_12 0 2179))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_11 2910 644 (by decide +kernel)) (Block.ok.part holds29_12 0 2179 (by decide +kernel)))

theorem holds28_13 : Block.ok 17 data28_13 :=
  Block.pass (b := (Block.add (Block.part data29_10 3440 114) (Block.part data29_11 0 2910))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_10 3440 114 (by decide +kernel)) (Block.ok.part holds29_11 0 2910 (by decide +kernel)))

theorem holds28_12 : Block.ok 17 data28_12 :=
  Block.pass (b := (Block.part data29_10 336 3104)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_10 336 3104 (by decide +kernel))

theorem holds28_11 : Block.ok 17 data28_11 :=
  Block.pass (b := (Block.add (Block.part data29_9 534 3019) (Block.part data29_10 0 336))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_9 534 3019 (by decide +kernel)) (Block.ok.part holds29_10 0 336 (by decide +kernel)))

theorem holds28_10 : Block.ok 17 data28_10 :=
  Block.pass (b := (Block.add (Block.part data29_8 653 2901) (Block.part data29_9 0 534))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_8 653 2901 (by decide +kernel)) (Block.ok.part holds29_9 0 534 (by decide +kernel)))

theorem holds28_9 : Block.ok 17 data28_9 :=
  Block.pass (b := (Block.add (Block.part data29_7 676 2878) (Block.part data29_8 0 653))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_7 676 2878 (by decide +kernel)) (Block.ok.part holds29_8 0 653 (by decide +kernel)))

theorem holds28_8 : Block.ok 17 data28_8 :=
  Block.pass (b := (Block.add (Block.part data29_6 861 2692) (Block.part data29_7 0 676))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_6 861 2692 (by decide +kernel)) (Block.ok.part holds29_7 0 676 (by decide +kernel)))

theorem holds28_7 : Block.ok 17 data28_7 :=
  Block.pass (b := (Block.add (Block.part data29_5 1092 2462) (Block.part data29_6 0 861))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_5 1092 2462 (by decide +kernel)) (Block.ok.part holds29_6 0 861 (by decide +kernel)))

theorem holds28_6 : Block.ok 17 data28_6 :=
  Block.pass (b := (Block.add (Block.part data29_4 1409 2145) (Block.part data29_5 0 1092))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_4 1409 2145 (by decide +kernel)) (Block.ok.part holds29_5 0 1092 (by decide +kernel)))

theorem holds28_5 : Block.ok 17 data28_5 :=
  Block.pass (b := (Block.add (Block.part data29_3 1857 1696) (Block.part data29_4 0 1409))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_3 1857 1696 (by decide +kernel)) (Block.ok.part holds29_4 0 1409 (by decide +kernel)))

theorem holds28_4 : Block.ok 17 data28_4 :=
  Block.pass (b := (Block.add (Block.part data29_2 2526 1028) (Block.part data29_3 0 1857))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_2 2526 1028 (by decide +kernel)) (Block.ok.part holds29_3 0 1857 (by decide +kernel)))

theorem holds28_3 : Block.ok 17 data28_3 :=
  Block.pass (b := (Block.add (Block.part data29_1 3381 173) (Block.part data29_2 0 2526))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_1 3381 173 (by decide +kernel)) (Block.ok.part holds29_2 0 2526 (by decide +kernel)))

theorem holds28_2 : Block.ok 17 data28_2 :=
  Block.pass (b := (Block.part data29_1 1056 2325)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_1 1056 2325 (by decide +kernel))

theorem holds28_1 : Block.ok 17 data28_1 :=
  Block.pass (b := (Block.add (Block.part data29_0 2300 1253) (Block.part data29_1 0 1056))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_0 2300 1253 (by decide +kernel)) (Block.ok.part holds29_1 0 1056 (by decide +kernel)))

theorem holds28_0 : Block.ok 17 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 2300)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 2300 (by decide +kernel))

theorem holds27_32 : Block.ok 17 data27_32 :=
  Block.pass (b := (Block.add (Block.part data28_33 3255 278) data28_34)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_33 3255 278 (by decide +kernel)) holds28_34)

theorem holds27_31 : Block.ok 17 data27_31 :=
  Block.pass (b := (Block.add (Block.part data28_32 2772 761) (Block.part data28_33 0 3255))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_32 2772 761 (by decide +kernel)) (Block.ok.part holds28_33 0 3255 (by decide +kernel)))

theorem holds27_30 : Block.ok 17 data27_30 :=
  Block.pass (b := (Block.add (Block.part data28_31 2175 1358) (Block.part data28_32 0 2772))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_31 2175 1358 (by decide +kernel)) (Block.ok.part holds28_32 0 2772 (by decide +kernel)))

theorem holds27_29 : Block.ok 17 data27_29 :=
  Block.pass (b := (Block.add (Block.part data28_30 1551 1982) (Block.part data28_31 0 2175))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_30 1551 1982 (by decide +kernel)) (Block.ok.part holds28_31 0 2175 (by decide +kernel)))

theorem holds27_28 : Block.ok 17 data27_28 :=
  Block.pass (b := (Block.add (Block.part data28_29 931 2602) (Block.part data28_30 0 1551))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_29 931 2602 (by decide +kernel)) (Block.ok.part holds28_30 0 1551 (by decide +kernel)))

theorem holds27_27 : Block.ok 17 data27_27 :=
  Block.pass (b := (Block.add (Block.part data28_28 751 2782) (Block.part data28_29 0 931))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_28 751 2782 (by decide +kernel)) (Block.ok.part holds28_29 0 931 (by decide +kernel)))

theorem holds27_26 : Block.ok 17 data27_26 :=
  Block.pass (b := (Block.add (Block.part data28_27 817 2716) (Block.part data28_28 0 751))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_27 817 2716 (by decide +kernel)) (Block.ok.part holds28_28 0 751 (by decide +kernel)))

theorem holds27_25 : Block.ok 17 data27_25 :=
  Block.pass (b := (Block.add (Block.part data28_26 1053 2480) (Block.part data28_27 0 817))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_26 1053 2480 (by decide +kernel)) (Block.ok.part holds28_27 0 817 (by decide +kernel)))

theorem holds27_24 : Block.ok 17 data27_24 :=
  Block.pass (b := (Block.add (Block.part data28_25 1279 2254) (Block.part data28_26 0 1053))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_25 1279 2254 (by decide +kernel)) (Block.ok.part holds28_26 0 1053 (by decide +kernel)))

theorem holds27_23 : Block.ok 17 data27_23 :=
  Block.pass (b := (Block.add (Block.part data28_24 1386 2147) (Block.part data28_25 0 1279))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_24 1386 2147 (by decide +kernel)) (Block.ok.part holds28_25 0 1279 (by decide +kernel)))

theorem holds27_22 : Block.ok 17 data27_22 :=
  Block.pass (b := (Block.add (Block.part data28_23 1256 2277) (Block.part data28_24 0 1386))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_23 1256 2277 (by decide +kernel)) (Block.ok.part holds28_24 0 1386 (by decide +kernel)))

theorem holds27_21 : Block.ok 17 data27_21 :=
  Block.pass (b := (Block.add (Block.part data28_22 853 2680) (Block.part data28_23 0 1256))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_22 853 2680 (by decide +kernel)) (Block.ok.part holds28_23 0 1256 (by decide +kernel)))

theorem holds27_20 : Block.ok 17 data27_20 :=
  Block.pass (b := (Block.add (Block.part data28_21 520 3013) (Block.part data28_22 0 853))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_21 520 3013 (by decide +kernel)) (Block.ok.part holds28_22 0 853 (by decide +kernel)))

theorem holds27_19 : Block.ok 17 data27_19 :=
  Block.pass (b := (Block.add (Block.part data28_20 165 3368) (Block.part data28_21 0 520))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_20 165 3368 (by decide +kernel)) (Block.ok.part holds28_21 0 520 (by decide +kernel)))

theorem holds27_18 : Block.ok 17 data27_18 :=
  Block.pass (b := (Block.add (Block.part data28_18 3437 96) (Block.add data28_19 (Block.part data28_20 0 165)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_18 3437 96 (by decide +kernel)) (Block.ok.add holds28_19 (Block.ok.part holds28_20 0 165 (by decide +kernel))))

theorem holds27_17 : Block.ok 17 data27_17 :=
  Block.pass (b := (Block.add (Block.part data28_17 3201 332) (Block.part data28_18 0 3437))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_17 3201 332 (by decide +kernel)) (Block.ok.part holds28_18 0 3437 (by decide +kernel)))

theorem holds27_16 : Block.ok 17 data27_16 :=
  Block.pass (b := (Block.add (Block.part data28_16 2955 578) (Block.part data28_17 0 3201))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_16 2955 578 (by decide +kernel)) (Block.ok.part holds28_17 0 3201 (by decide +kernel)))

theorem holds27_15 : Block.ok 17 data27_15 :=
  Block.pass (b := (Block.add (Block.part data28_15 2999 534) (Block.part data28_16 0 2955))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_15 2999 534 (by decide +kernel)) (Block.ok.part holds28_16 0 2955 (by decide +kernel)))

theorem holds27_14 : Block.ok 17 data27_14 :=
  Block.pass (b := (Block.add (Block.part data28_14 3170 363) (Block.part data28_15 0 2999))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_14 3170 363 (by decide +kernel)) (Block.ok.part holds28_15 0 2999 (by decide +kernel)))
