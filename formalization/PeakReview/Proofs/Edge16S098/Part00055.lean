module

public import PeakReview.Proofs.Edge16S098.Part00048

/-! Terminal root 16. The kernel checks every transition on 166,154 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S098
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_37 946 3081) (Block.part data20_38 0 1703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 946 3081 (by decide +kernel)) (Block.ok.part holds20_38 0 1703 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_36 254 3773) (Block.part data20_37 0 946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 254 3773 (by decide +kernel)) (Block.ok.part holds20_37 0 946 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_34 3675 352) (Block.add data20_35 (Block.part data20_36 0 254)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 3675 352 (by decide +kernel)) (Block.ok.add holds20_35 (Block.ok.part holds20_36 0 254 (by decide +kernel))))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_33 3054 973) (Block.part data20_34 0 3675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 3054 973 (by decide +kernel)) (Block.ok.part holds20_34 0 3675 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_32 2343 1684) (Block.part data20_33 0 3054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 2343 1684 (by decide +kernel)) (Block.ok.part holds20_33 0 3054 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_31 1638 2389) (Block.part data20_32 0 2343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 1638 2389 (by decide +kernel)) (Block.ok.part holds20_32 0 2343 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_30 883 3144) (Block.part data20_31 0 1638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 883 3144 (by decide +kernel)) (Block.ok.part holds20_31 0 1638 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_29 196 3831) (Block.part data20_30 0 883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 196 3831 (by decide +kernel)) (Block.ok.part holds20_30 0 883 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_27 3602 425) (Block.add data20_28 (Block.part data20_29 0 196)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 3602 425 (by decide +kernel)) (Block.ok.add holds20_28 (Block.ok.part holds20_29 0 196 (by decide +kernel))))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_26 3071 956) (Block.part data20_27 0 3602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 3071 956 (by decide +kernel)) (Block.ok.part holds20_27 0 3602 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_25 2674 1353) (Block.part data20_26 0 3071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 2674 1353 (by decide +kernel)) (Block.ok.part holds20_26 0 3071 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_24 2102 1925) (Block.part data20_25 0 2674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 2102 1925 (by decide +kernel)) (Block.ok.part holds20_25 0 2674 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_23 1434 2593) (Block.part data20_24 0 2102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 1434 2593 (by decide +kernel)) (Block.ok.part holds20_24 0 2102 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_22 1004 3023) (Block.part data20_23 0 1434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 1004 3023 (by decide +kernel)) (Block.ok.part holds20_23 0 1434 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_21 506 3520) (Block.part data20_22 0 1004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 506 3520 (by decide +kernel)) (Block.ok.part holds20_22 0 1004 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_20 75 3952) (Block.part data20_21 0 506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 75 3952 (by decide +kernel)) (Block.ok.part holds20_21 0 506 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_18 3758 269) (Block.add data20_19 (Block.part data20_20 0 75)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 3758 269 (by decide +kernel)) (Block.ok.add holds20_19 (Block.ok.part holds20_20 0 75 (by decide +kernel))))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_17 3533 494) (Block.part data20_18 0 3758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 3533 494 (by decide +kernel)) (Block.ok.part holds20_18 0 3758 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_16 3344 683) (Block.part data20_17 0 3533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 3344 683 (by decide +kernel)) (Block.ok.part holds20_17 0 3533 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_15 3063 964) (Block.part data20_16 0 3344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 3063 964 (by decide +kernel)) (Block.ok.part holds20_16 0 3344 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_14 2712 1315) (Block.part data20_15 0 3063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 2712 1315 (by decide +kernel)) (Block.ok.part holds20_15 0 3063 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_13 2373 1654) (Block.part data20_14 0 2712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2373 1654 (by decide +kernel)) (Block.ok.part holds20_14 0 2712 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_12 2048 1979) (Block.part data20_13 0 2373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2048 1979 (by decide +kernel)) (Block.ok.part holds20_13 0 2373 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_11 1820 2207) (Block.part data20_12 0 2048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1820 2207 (by decide +kernel)) (Block.ok.part holds20_12 0 2048 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_10 1748 2279) (Block.part data20_11 0 1820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 1748 2279 (by decide +kernel)) (Block.ok.part holds20_11 0 1820 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_9 1838 2189) (Block.part data20_10 0 1748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 1838 2189 (by decide +kernel)) (Block.ok.part holds20_10 0 1748 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_8 2110 1917) (Block.part data20_9 0 1838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2110 1917 (by decide +kernel)) (Block.ok.part holds20_9 0 1838 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_7 2316 1711) (Block.part data20_8 0 2110))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2316 1711 (by decide +kernel)) (Block.ok.part holds20_8 0 2110 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 2471 1556) (Block.part data20_7 0 2316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 2471 1556 (by decide +kernel)) (Block.ok.part holds20_7 0 2316 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 2650 1377) (Block.part data20_6 0 2471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2650 1377 (by decide +kernel)) (Block.ok.part holds20_6 0 2471 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 2752 1275) (Block.part data20_5 0 2650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 2752 1275 (by decide +kernel)) (Block.ok.part holds20_5 0 2650 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 2881 1146) (Block.part data20_4 0 2752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2881 1146 (by decide +kernel)) (Block.ok.part holds20_4 0 2752 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 3083 944) (Block.part data20_3 0 2881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 3083 944 (by decide +kernel)) (Block.ok.part holds20_3 0 2881 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 3259 768) (Block.part data20_2 0 3083))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3259 768 (by decide +kernel)) (Block.ok.part holds20_2 0 3083 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3692 334) (Block.part data20_1 0 3259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3692 334 (by decide +kernel)) (Block.ok.part holds20_1 0 3259 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3692)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3692 (by decide +kernel))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_37 2736 1213) data19_38)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 2736 1213 (by decide +kernel)) holds19_38)

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_36 1488 2461) (Block.part data19_37 0 2736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 1488 2461 (by decide +kernel)) (Block.ok.part holds19_37 0 2736 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_35 256 3692) (Block.part data19_36 0 1488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 256 3692 (by decide +kernel)) (Block.ok.part holds19_36 0 1488 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_33 3035 914) (Block.add data19_34 (Block.part data19_35 0 256)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 3035 914 (by decide +kernel)) (Block.ok.add holds19_34 (Block.ok.part holds19_35 0 256 (by decide +kernel))))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_32 2007 1942) (Block.part data19_33 0 3035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 2007 1942 (by decide +kernel)) (Block.ok.part holds19_33 0 3035 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_31 937 3011) (Block.part data19_32 0 2007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 937 3011 (by decide +kernel)) (Block.ok.part holds19_32 0 2007 (by decide +kernel)))
