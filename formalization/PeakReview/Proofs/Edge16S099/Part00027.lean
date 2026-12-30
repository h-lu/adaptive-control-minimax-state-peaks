module

public import PeakReview.Proofs.Edge16S099.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,068 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S099
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds26_16 : Block.ok 16 data26_16 :=
  Block.pass (b := (Block.add (Block.part data27_13 1536 2473) (Block.part data27_14 0 972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_13 1536 2473 (by decide +kernel)) (Block.ok.part holds27_14 0 972 (by decide +kernel)))

theorem holds26_15 : Block.ok 16 data26_15 :=
  Block.pass (b := (Block.add (Block.part data27_12 2197 1813) (Block.part data27_13 0 1536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_12 2197 1813 (by decide +kernel)) (Block.ok.part holds27_13 0 1536 (by decide +kernel)))

theorem holds26_14 : Block.ok 16 data26_14 :=
  Block.pass (b := (Block.add (Block.part data27_11 2893 1116) (Block.part data27_12 0 2197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_11 2893 1116 (by decide +kernel)) (Block.ok.part holds27_12 0 2197 (by decide +kernel)))

theorem holds26_13 : Block.ok 16 data26_13 :=
  Block.pass (b := (Block.add (Block.part data27_10 3624 386) (Block.part data27_11 0 2893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_10 3624 386 (by decide +kernel)) (Block.ok.part holds27_11 0 2893 (by decide +kernel)))

theorem holds26_12 : Block.ok 16 data26_12 :=
  Block.pass (b := (Block.part data27_10 73 3551)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_10 73 3551 (by decide +kernel))

theorem holds26_11 : Block.ok 16 data26_11 :=
  Block.pass (b := (Block.add (Block.part data27_9 344 3665) (Block.part data27_10 0 73))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_9 344 3665 (by decide +kernel)) (Block.ok.part holds27_10 0 73 (by decide +kernel)))

theorem holds26_10 : Block.ok 16 data26_10 :=
  Block.pass (b := (Block.add (Block.part data27_8 654 3355) (Block.part data27_9 0 344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_8 654 3355 (by decide +kernel)) (Block.ok.part holds27_9 0 344 (by decide +kernel)))

theorem holds26_9 : Block.ok 16 data26_9 :=
  Block.pass (b := (Block.add (Block.part data27_7 1002 3008) (Block.part data27_8 0 654))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_7 1002 3008 (by decide +kernel)) (Block.ok.part holds27_8 0 654 (by decide +kernel)))

theorem holds26_8 : Block.ok 16 data26_8 :=
  Block.pass (b := (Block.add (Block.part data27_6 1289 2720) (Block.part data27_7 0 1002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_6 1289 2720 (by decide +kernel)) (Block.ok.part holds27_7 0 1002 (by decide +kernel)))

theorem holds26_7 : Block.ok 16 data26_7 :=
  Block.pass (b := (Block.add (Block.part data27_5 1561 2449) (Block.part data27_6 0 1289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 1561 2449 (by decide +kernel)) (Block.ok.part holds27_6 0 1289 (by decide +kernel)))

theorem holds26_6 : Block.ok 16 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_4 2190 1819) (Block.part data27_5 0 1561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 2190 1819 (by decide +kernel)) (Block.ok.part holds27_5 0 1561 (by decide +kernel)))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_3 2904 1105) (Block.part data27_4 0 2190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 2904 1105 (by decide +kernel)) (Block.ok.part holds27_4 0 2190 (by decide +kernel)))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_2 3641 369) (Block.part data27_3 0 2904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 3641 369 (by decide +kernel)) (Block.ok.part holds27_3 0 2904 (by decide +kernel)))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.part data27_2 643 2998)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_2 643 2998 (by decide +kernel))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_1 1614 2395) (Block.part data27_2 0 643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 1614 2395 (by decide +kernel)) (Block.ok.part holds27_2 0 643 (by decide +kernel)))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 2597 1412) (Block.part data27_1 0 1614))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 2597 1412 (by decide +kernel)) (Block.ok.part holds27_1 0 1614 (by decide +kernel)))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 2597)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 2597 (by decide +kernel))

theorem holds25_44 : Block.ok 16 data25_44 :=
  Block.pass (b := (Block.add (Block.part data26_43 3261 755) data26_44)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_43 3261 755 (by decide +kernel)) holds26_44)

theorem holds25_43 : Block.ok 16 data25_43 :=
  Block.pass (b := (Block.add (Block.part data26_42 2428 1588) (Block.part data26_43 0 3261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_42 2428 1588 (by decide +kernel)) (Block.ok.part holds26_43 0 3261 (by decide +kernel)))

theorem holds25_42 : Block.ok 16 data25_42 :=
  Block.pass (b := (Block.add (Block.part data26_41 1762 2255) (Block.part data26_42 0 2428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_41 1762 2255 (by decide +kernel)) (Block.ok.part holds26_42 0 2428 (by decide +kernel)))

theorem holds25_41 : Block.ok 16 data25_41 :=
  Block.pass (b := (Block.add (Block.part data26_40 1222 2794) (Block.part data26_41 0 1762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_40 1222 2794 (by decide +kernel)) (Block.ok.part holds26_41 0 1762 (by decide +kernel)))

theorem holds25_40 : Block.ok 16 data25_40 :=
  Block.pass (b := (Block.add (Block.part data26_39 721 3295) (Block.part data26_40 0 1222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_39 721 3295 (by decide +kernel)) (Block.ok.part holds26_40 0 1222 (by decide +kernel)))

theorem holds25_39 : Block.ok 16 data25_39 :=
  Block.pass (b := (Block.add (Block.part data26_38 89 3928) (Block.part data26_39 0 721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_38 89 3928 (by decide +kernel)) (Block.ok.part holds26_39 0 721 (by decide +kernel)))

theorem holds25_38 : Block.ok 16 data25_38 :=
  Block.pass (b := (Block.add (Block.part data26_36 3667 349) (Block.add data26_37 (Block.part data26_38 0 89)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_36 3667 349 (by decide +kernel)) (Block.ok.add holds26_37 (Block.ok.part holds26_38 0 89 (by decide +kernel))))

theorem holds25_37 : Block.ok 16 data25_37 :=
  Block.pass (b := (Block.add (Block.part data26_35 3238 778) (Block.part data26_36 0 3667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_35 3238 778 (by decide +kernel)) (Block.ok.part holds26_36 0 3667 (by decide +kernel)))

theorem holds25_36 : Block.ok 16 data25_36 :=
  Block.pass (b := (Block.add (Block.part data26_34 2955 1062) (Block.part data26_35 0 3238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_34 2955 1062 (by decide +kernel)) (Block.ok.part holds26_35 0 3238 (by decide +kernel)))

theorem holds25_35 : Block.ok 16 data25_35 :=
  Block.pass (b := (Block.add (Block.part data26_33 2696 1320) (Block.part data26_34 0 2955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_33 2696 1320 (by decide +kernel)) (Block.ok.part holds26_34 0 2955 (by decide +kernel)))

theorem holds25_34 : Block.ok 16 data25_34 :=
  Block.pass (b := (Block.add (Block.part data26_32 2429 1587) (Block.part data26_33 0 2696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_32 2429 1587 (by decide +kernel)) (Block.ok.part holds26_33 0 2696 (by decide +kernel)))

theorem holds25_33 : Block.ok 16 data25_33 :=
  Block.pass (b := (Block.add (Block.part data26_31 2328 1689) (Block.part data26_32 0 2429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_31 2328 1689 (by decide +kernel)) (Block.ok.part holds26_32 0 2429 (by decide +kernel)))

theorem holds25_32 : Block.ok 16 data25_32 :=
  Block.pass (b := (Block.add (Block.part data26_30 2237 1779) (Block.part data26_31 0 2328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_30 2237 1779 (by decide +kernel)) (Block.ok.part holds26_31 0 2328 (by decide +kernel)))

theorem holds25_31 : Block.ok 16 data25_31 :=
  Block.pass (b := (Block.add (Block.part data26_29 2062 1954) (Block.part data26_30 0 2237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_29 2062 1954 (by decide +kernel)) (Block.ok.part holds26_30 0 2237 (by decide +kernel)))

theorem holds25_30 : Block.ok 16 data25_30 :=
  Block.pass (b := (Block.add (Block.part data26_28 1936 2080) (Block.part data26_29 0 2062))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_28 1936 2080 (by decide +kernel)) (Block.ok.part holds26_29 0 2062 (by decide +kernel)))

theorem holds25_29 : Block.ok 16 data25_29 :=
  Block.pass (b := (Block.add (Block.part data26_27 1607 2410) (Block.part data26_28 0 1936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_27 1607 2410 (by decide +kernel)) (Block.ok.part holds26_28 0 1936 (by decide +kernel)))

theorem holds25_28 : Block.ok 16 data25_28 :=
  Block.pass (b := (Block.add (Block.part data26_26 1365 2651) (Block.part data26_27 0 1607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_26 1365 2651 (by decide +kernel)) (Block.ok.part holds26_27 0 1607 (by decide +kernel)))

theorem holds25_27 : Block.ok 16 data25_27 :=
  Block.pass (b := (Block.add (Block.part data26_25 1181 2835) (Block.part data26_26 0 1365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_25 1181 2835 (by decide +kernel)) (Block.ok.part holds26_26 0 1365 (by decide +kernel)))

theorem holds25_26 : Block.ok 16 data25_26 :=
  Block.pass (b := (Block.add (Block.part data26_24 1078 2939) (Block.part data26_25 0 1181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_24 1078 2939 (by decide +kernel)) (Block.ok.part holds26_25 0 1181 (by decide +kernel)))

theorem holds25_25 : Block.ok 16 data25_25 :=
  Block.pass (b := (Block.add (Block.part data26_23 966 3050) (Block.part data26_24 0 1078))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_23 966 3050 (by decide +kernel)) (Block.ok.part holds26_24 0 1078 (by decide +kernel)))

theorem holds25_24 : Block.ok 16 data25_24 :=
  Block.pass (b := (Block.add (Block.part data26_22 1024 2992) (Block.part data26_23 0 966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_22 1024 2992 (by decide +kernel)) (Block.ok.part holds26_23 0 966 (by decide +kernel)))

theorem holds25_23 : Block.ok 16 data25_23 :=
  Block.pass (b := (Block.add (Block.part data26_21 991 3025) (Block.part data26_22 0 1024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_21 991 3025 (by decide +kernel)) (Block.ok.part holds26_22 0 1024 (by decide +kernel)))

theorem holds25_22 : Block.ok 16 data25_22 :=
  Block.pass (b := (Block.add (Block.part data26_20 1096 2921) (Block.part data26_21 0 991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_20 1096 2921 (by decide +kernel)) (Block.ok.part holds26_21 0 991 (by decide +kernel)))

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.add (Block.part data26_19 1251 2765) (Block.part data26_20 0 1096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_19 1251 2765 (by decide +kernel)) (Block.ok.part holds26_20 0 1096 (by decide +kernel)))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.add (Block.part data26_18 1457 2559) (Block.part data26_19 0 1251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_18 1457 2559 (by decide +kernel)) (Block.ok.part holds26_19 0 1251 (by decide +kernel)))
