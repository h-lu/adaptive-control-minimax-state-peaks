module

public import PeakReview.Proofs.Edge16S111.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,831 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S111
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds26_33 : Block.ok 16 data26_33 :=
  Block.pass (b := (Block.add (Block.part data27_29 3755 239) (Block.part data27_30 0 2702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_29 3755 239 (by decide +kernel)) (Block.ok.part holds27_30 0 2702 (by decide +kernel)))

theorem holds26_32 : Block.ok 16 data26_32 :=
  Block.pass (b := (Block.part data27_29 421 3334)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_29 421 3334 (by decide +kernel))

theorem holds26_31 : Block.ok 16 data26_31 :=
  Block.pass (b := (Block.add (Block.part data27_28 627 3366) (Block.part data27_29 0 421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_28 627 3366 (by decide +kernel)) (Block.ok.part holds27_29 0 421 (by decide +kernel)))

theorem holds26_30 : Block.ok 16 data26_30 :=
  Block.pass (b := (Block.add (Block.part data27_27 790 3204) (Block.part data27_28 0 627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_27 790 3204 (by decide +kernel)) (Block.ok.part holds27_28 0 627 (by decide +kernel)))

theorem holds26_29 : Block.ok 16 data26_29 :=
  Block.pass (b := (Block.add (Block.part data27_26 947 3047) (Block.part data27_27 0 790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_26 947 3047 (by decide +kernel)) (Block.ok.part holds27_27 0 790 (by decide +kernel)))

theorem holds26_28 : Block.ok 16 data26_28 :=
  Block.pass (b := (Block.add (Block.part data27_25 964 3030) (Block.part data27_26 0 947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_25 964 3030 (by decide +kernel)) (Block.ok.part holds27_26 0 947 (by decide +kernel)))

theorem holds26_27 : Block.ok 16 data26_27 :=
  Block.pass (b := (Block.add (Block.part data27_24 874 3119) (Block.part data27_25 0 964))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_24 874 3119 (by decide +kernel)) (Block.ok.part holds27_25 0 964 (by decide +kernel)))

theorem holds26_26 : Block.ok 16 data26_26 :=
  Block.pass (b := (Block.add (Block.part data27_23 966 3028) (Block.part data27_24 0 874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_23 966 3028 (by decide +kernel)) (Block.ok.part holds27_24 0 874 (by decide +kernel)))

theorem holds26_25 : Block.ok 16 data26_25 :=
  Block.pass (b := (Block.add (Block.part data27_22 1144 2850) (Block.part data27_23 0 966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_22 1144 2850 (by decide +kernel)) (Block.ok.part holds27_23 0 966 (by decide +kernel)))

theorem holds26_24 : Block.ok 16 data26_24 :=
  Block.pass (b := (Block.add (Block.part data27_21 1353 2641) (Block.part data27_22 0 1144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_21 1353 2641 (by decide +kernel)) (Block.ok.part holds27_22 0 1144 (by decide +kernel)))

theorem holds26_23 : Block.ok 16 data26_23 :=
  Block.pass (b := (Block.add (Block.part data27_20 1824 2169) (Block.part data27_21 0 1353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_20 1824 2169 (by decide +kernel)) (Block.ok.part holds27_21 0 1353 (by decide +kernel)))

theorem holds26_22 : Block.ok 16 data26_22 :=
  Block.pass (b := (Block.add (Block.part data27_19 2324 1670) (Block.part data27_20 0 1824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_19 2324 1670 (by decide +kernel)) (Block.ok.part holds27_20 0 1824 (by decide +kernel)))

theorem holds26_21 : Block.ok 16 data26_21 :=
  Block.pass (b := (Block.add (Block.part data27_18 2770 1224) (Block.part data27_19 0 2324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_18 2770 1224 (by decide +kernel)) (Block.ok.part holds27_19 0 2324 (by decide +kernel)))

theorem holds26_20 : Block.ok 16 data26_20 :=
  Block.pass (b := (Block.add (Block.part data27_17 3453 541) (Block.part data27_18 0 2770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_17 3453 541 (by decide +kernel)) (Block.ok.part holds27_18 0 2770 (by decide +kernel)))

theorem holds26_19 : Block.ok 16 data26_19 :=
  Block.pass (b := (Block.add (Block.part data27_16 3775 218) (Block.part data27_17 0 3453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_16 3775 218 (by decide +kernel)) (Block.ok.part holds27_17 0 3453 (by decide +kernel)))

theorem holds26_18 : Block.ok 16 data26_18 :=
  Block.pass (b := (Block.part data27_16 172 3603)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_16 172 3603 (by decide +kernel))

theorem holds26_17 : Block.ok 16 data26_17 :=
  Block.pass (b := (Block.add (Block.part data27_15 455 3539) (Block.part data27_16 0 172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_15 455 3539 (by decide +kernel)) (Block.ok.part holds27_16 0 172 (by decide +kernel)))

theorem holds26_16 : Block.ok 16 data26_16 :=
  Block.pass (b := (Block.add (Block.part data27_14 574 3420) (Block.part data27_15 0 455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_14 574 3420 (by decide +kernel)) (Block.ok.part holds27_15 0 455 (by decide +kernel)))

theorem holds26_15 : Block.ok 16 data26_15 :=
  Block.pass (b := (Block.add (Block.part data27_13 851 3143) (Block.part data27_14 0 574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_13 851 3143 (by decide +kernel)) (Block.ok.part holds27_14 0 574 (by decide +kernel)))

theorem holds26_14 : Block.ok 16 data26_14 :=
  Block.pass (b := (Block.add (Block.part data27_12 1300 2693) (Block.part data27_13 0 851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_12 1300 2693 (by decide +kernel)) (Block.ok.part holds27_13 0 851 (by decide +kernel)))

theorem holds26_13 : Block.ok 16 data26_13 :=
  Block.pass (b := (Block.add (Block.part data27_11 1662 2332) (Block.part data27_12 0 1300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_11 1662 2332 (by decide +kernel)) (Block.ok.part holds27_12 0 1300 (by decide +kernel)))

theorem holds26_12 : Block.ok 16 data26_12 :=
  Block.pass (b := (Block.add (Block.part data27_10 2238 1756) (Block.part data27_11 0 1662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_10 2238 1756 (by decide +kernel)) (Block.ok.part holds27_11 0 1662 (by decide +kernel)))

theorem holds26_11 : Block.ok 16 data26_11 :=
  Block.pass (b := (Block.add (Block.part data27_9 3020 974) (Block.part data27_10 0 2238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_9 3020 974 (by decide +kernel)) (Block.ok.part holds27_10 0 2238 (by decide +kernel)))

theorem holds26_10 : Block.ok 16 data26_10 :=
  Block.pass (b := (Block.add (Block.part data27_8 3707 286) (Block.part data27_9 0 3020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_8 3707 286 (by decide +kernel)) (Block.ok.part holds27_9 0 3020 (by decide +kernel)))

theorem holds26_9 : Block.ok 16 data26_9 :=
  Block.pass (b := (Block.add (Block.part data27_7 3943 51) (Block.part data27_8 0 3707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_7 3943 51 (by decide +kernel)) (Block.ok.part holds27_8 0 3707 (by decide +kernel)))

theorem holds26_8 : Block.ok 16 data26_8 :=
  Block.pass (b := (Block.part data27_7 122 3821)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_7 122 3821 (by decide +kernel))

theorem holds26_7 : Block.ok 16 data26_7 :=
  Block.pass (b := (Block.add (Block.part data27_6 302 3692) (Block.part data27_7 0 122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_6 302 3692 (by decide +kernel)) (Block.ok.part holds27_7 0 122 (by decide +kernel)))

theorem holds26_6 : Block.ok 16 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_5 480 3514) (Block.part data27_6 0 302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 480 3514 (by decide +kernel)) (Block.ok.part holds27_6 0 302 (by decide +kernel)))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_4 820 3173) (Block.part data27_5 0 480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 820 3173 (by decide +kernel)) (Block.ok.part holds27_5 0 480 (by decide +kernel)))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_3 1281 2713) (Block.part data27_4 0 820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 1281 2713 (by decide +kernel)) (Block.ok.part holds27_4 0 820 (by decide +kernel)))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_2 1770 2224) (Block.part data27_3 0 1281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 1770 2224 (by decide +kernel)) (Block.ok.part holds27_3 0 1281 (by decide +kernel)))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_1 2538 1456) (Block.part data27_2 0 1770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 2538 1456 (by decide +kernel)) (Block.ok.part holds27_2 0 1770 (by decide +kernel)))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 3142 851) (Block.part data27_1 0 2538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 3142 851 (by decide +kernel)) (Block.ok.part holds27_1 0 2538 (by decide +kernel)))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 3142)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 3142 (by decide +kernel))

theorem holds25_36 : Block.ok 16 data25_36 :=
  Block.pass (b := (Block.add (Block.part data26_38 3778 243) data26_39)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_38 3778 243 (by decide +kernel)) holds26_39)

theorem holds25_35 : Block.ok 16 data25_35 :=
  Block.pass (b := (Block.add (Block.part data26_37 3893 128) (Block.part data26_38 0 3778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_37 3893 128 (by decide +kernel)) (Block.ok.part holds26_38 0 3778 (by decide +kernel)))

theorem holds25_34 : Block.ok 16 data25_34 :=
  Block.pass (b := (Block.add (Block.part data26_36 3562 459) (Block.part data26_37 0 3893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_36 3562 459 (by decide +kernel)) (Block.ok.part holds26_37 0 3893 (by decide +kernel)))

theorem holds25_33 : Block.ok 16 data25_33 :=
  Block.pass (b := (Block.add (Block.part data26_35 3401 620) (Block.part data26_36 0 3562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_35 3401 620 (by decide +kernel)) (Block.ok.part holds26_36 0 3562 (by decide +kernel)))

theorem holds25_32 : Block.ok 16 data25_32 :=
  Block.pass (b := (Block.add (Block.part data26_34 3471 551) (Block.part data26_35 0 3401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_34 3471 551 (by decide +kernel)) (Block.ok.part holds26_35 0 3401 (by decide +kernel)))

theorem holds25_31 : Block.ok 16 data25_31 :=
  Block.pass (b := (Block.add (Block.part data26_33 3675 346) (Block.part data26_34 0 3471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_33 3675 346 (by decide +kernel)) (Block.ok.part holds26_34 0 3471 (by decide +kernel)))

theorem holds25_30 : Block.ok 16 data25_30 :=
  Block.pass (b := (Block.add (Block.part data26_32 3787 234) (Block.part data26_33 0 3675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_32 3787 234 (by decide +kernel)) (Block.ok.part holds26_33 0 3675 (by decide +kernel)))

theorem holds25_29 : Block.ok 16 data25_29 :=
  Block.pass (b := (Block.add (Block.part data26_31 3479 542) (Block.part data26_32 0 3787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_31 3479 542 (by decide +kernel)) (Block.ok.part holds26_32 0 3787 (by decide +kernel)))
