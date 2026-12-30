module

public import PeakReview.Proofs.Face17.Part00027

/-! Terminal root 17. The kernel checks every transition on 149,007 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face17
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds29_29 : Block.ok 17 data29_29 :=
  Block.pass (b := (Block.add (Block.part data30_24 1173 2360) (Block.part data30_25 0 989))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_24 1173 2360 (by decide +kernel)) (Block.ok.part holds30_25 0 989 (by decide +kernel)))

theorem holds29_28 : Block.ok 17 data29_28 :=
  Block.pass (b := (Block.add (Block.part data30_23 1282 2251) (Block.part data30_24 0 1173))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_23 1282 2251 (by decide +kernel)) (Block.ok.part holds30_24 0 1173 (by decide +kernel)))

theorem holds29_27 : Block.ok 17 data29_27 :=
  Block.pass (b := (Block.add (Block.part data30_22 1288 2245) (Block.part data30_23 0 1282))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_22 1288 2245 (by decide +kernel)) (Block.ok.part holds30_23 0 1282 (by decide +kernel)))

theorem holds29_26 : Block.ok 17 data29_26 :=
  Block.pass (b := (Block.add (Block.part data30_21 1382 2151) (Block.part data30_22 0 1288))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_21 1382 2151 (by decide +kernel)) (Block.ok.part holds30_22 0 1288 (by decide +kernel)))

theorem holds29_25 : Block.ok 17 data29_25 :=
  Block.pass (b := (Block.add (Block.part data30_20 1490 2043) (Block.part data30_21 0 1382))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_20 1490 2043 (by decide +kernel)) (Block.ok.part holds30_21 0 1382 (by decide +kernel)))

theorem holds29_24 : Block.ok 17 data29_24 :=
  Block.pass (b := (Block.add (Block.part data30_19 1880 1653) (Block.part data30_20 0 1490))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_19 1880 1653 (by decide +kernel)) (Block.ok.part holds30_20 0 1490 (by decide +kernel)))

theorem holds29_23 : Block.ok 17 data29_23 :=
  Block.pass (b := (Block.add (Block.part data30_18 2896 637) (Block.part data30_19 0 1880))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_18 2896 637 (by decide +kernel)) (Block.ok.part holds30_19 0 1880 (by decide +kernel)))

theorem holds29_22 : Block.ok 17 data29_22 :=
  Block.pass (b := (Block.part data30_18 355 2541)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_18 355 2541 (by decide +kernel))

theorem holds29_21 : Block.ok 17 data29_21 :=
  Block.pass (b := (Block.add (Block.part data30_17 1087 2446) (Block.part data30_18 0 355))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_17 1087 2446 (by decide +kernel)) (Block.ok.part holds30_18 0 355 (by decide +kernel)))

theorem holds29_20 : Block.ok 17 data29_20 :=
  Block.pass (b := (Block.add (Block.part data30_16 1566 1967) (Block.part data30_17 0 1087))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_16 1566 1967 (by decide +kernel)) (Block.ok.part holds30_17 0 1087 (by decide +kernel)))

theorem holds29_19 : Block.ok 17 data29_19 :=
  Block.pass (b := (Block.add (Block.part data30_15 1786 1747) (Block.part data30_16 0 1566))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_15 1786 1747 (by decide +kernel)) (Block.ok.part holds30_16 0 1566 (by decide +kernel)))

theorem holds29_18 : Block.ok 17 data29_18 :=
  Block.pass (b := (Block.add (Block.part data30_14 1951 1582) (Block.part data30_15 0 1786))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_14 1951 1582 (by decide +kernel)) (Block.ok.part holds30_15 0 1786 (by decide +kernel)))

theorem holds29_17 : Block.ok 17 data29_17 :=
  Block.pass (b := (Block.add (Block.part data30_13 2100 1433) (Block.part data30_14 0 1951))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_13 2100 1433 (by decide +kernel)) (Block.ok.part holds30_14 0 1951 (by decide +kernel)))

theorem holds29_16 : Block.ok 17 data29_16 :=
  Block.pass (b := (Block.add (Block.part data30_12 2292 1241) (Block.part data30_13 0 2100))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_12 2292 1241 (by decide +kernel)) (Block.ok.part holds30_13 0 2100 (by decide +kernel)))

theorem holds29_15 : Block.ok 17 data29_15 :=
  Block.pass (b := (Block.add (Block.part data30_11 2419 1114) (Block.part data30_12 0 2292))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_11 2419 1114 (by decide +kernel)) (Block.ok.part holds30_12 0 2292 (by decide +kernel)))

theorem holds29_14 : Block.ok 17 data29_14 :=
  Block.pass (b := (Block.add (Block.part data30_10 2780 753) (Block.part data30_11 0 2419))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_10 2780 753 (by decide +kernel)) (Block.ok.part holds30_11 0 2419 (by decide +kernel)))

theorem holds29_13 : Block.ok 17 data29_13 :=
  Block.pass (b := (Block.part data30_10 375 2405)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_10 375 2405 (by decide +kernel))

theorem holds29_12 : Block.ok 17 data29_12 :=
  Block.pass (b := (Block.add (Block.part data30_9 1730 1803) (Block.part data30_10 0 375))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_9 1730 1803 (by decide +kernel)) (Block.ok.part holds30_10 0 375 (by decide +kernel)))

theorem holds29_11 : Block.ok 17 data29_11 :=
  Block.pass (b := (Block.add (Block.part data30_8 2928 605) (Block.part data30_9 0 1730))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_8 2928 605 (by decide +kernel)) (Block.ok.part holds30_9 0 1730 (by decide +kernel)))

theorem holds29_10 : Block.ok 17 data29_10 :=
  Block.pass (b := (Block.part data30_8 98 2830)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_8 98 2830 (by decide +kernel))

theorem holds29_9 : Block.ok 17 data29_9 :=
  Block.pass (b := (Block.add (Block.part data30_7 484 3049) (Block.part data30_8 0 98))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_7 484 3049 (by decide +kernel)) (Block.ok.part holds30_8 0 98 (by decide +kernel)))

theorem holds29_8 : Block.ok 17 data29_8 :=
  Block.pass (b := (Block.add (Block.part data30_6 737 2796) (Block.part data30_7 0 484))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_6 737 2796 (by decide +kernel)) (Block.ok.part holds30_7 0 484 (by decide +kernel)))

theorem holds29_7 : Block.ok 17 data29_7 :=
  Block.pass (b := (Block.add (Block.part data30_5 955 2578) (Block.part data30_6 0 737))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_5 955 2578 (by decide +kernel)) (Block.ok.part holds30_6 0 737 (by decide +kernel)))

theorem holds29_6 : Block.ok 17 data29_6 :=
  Block.pass (b := (Block.add (Block.part data30_4 1244 2289) (Block.part data30_5 0 955))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_4 1244 2289 (by decide +kernel)) (Block.ok.part holds30_5 0 955 (by decide +kernel)))

theorem holds29_5 : Block.ok 17 data29_5 :=
  Block.pass (b := (Block.add (Block.part data30_3 1488 2045) (Block.part data30_4 0 1244))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_3 1488 2045 (by decide +kernel)) (Block.ok.part holds30_4 0 1244 (by decide +kernel)))

theorem holds29_4 : Block.ok 17 data29_4 :=
  Block.pass (b := (Block.add (Block.part data30_2 1828 1705) (Block.part data30_3 0 1488))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_2 1828 1705 (by decide +kernel)) (Block.ok.part holds30_3 0 1488 (by decide +kernel)))

theorem holds29_3 : Block.ok 17 data29_3 :=
  Block.pass (b := (Block.add (Block.part data30_1 2516 1017) (Block.part data30_2 0 1828))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_1 2516 1017 (by decide +kernel)) (Block.ok.part holds30_2 0 1828 (by decide +kernel)))

theorem holds29_2 : Block.ok 17 data29_2 :=
  Block.pass (b := (Block.add (Block.part data30_0 3512 21) (Block.part data30_1 0 2516))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_0 3512 21 (by decide +kernel)) (Block.ok.part holds30_1 0 2516 (by decide +kernel)))

theorem holds29_1 : Block.ok 17 data29_1 :=
  Block.pass (b := (Block.part data30_0 1626 1886)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 1626 1886 (by decide +kernel))

theorem holds29_0 : Block.ok 17 data29_0 :=
  Block.pass (b := (Block.part data30_0 0 1626)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 0 1626 (by decide +kernel))

theorem holds28_34 : Block.ok 17 data28_34 :=
  Block.pass (b := (Block.part data29_31 103 3451)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_31 103 3451 (by decide +kernel))

theorem holds28_33 : Block.ok 17 data28_33 :=
  Block.pass (b := (Block.add (Block.part data29_29 3417 137) (Block.add data29_30 (Block.part data29_31 0 103)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_29 3417 137 (by decide +kernel)) (Block.ok.add holds29_30 (Block.ok.part holds29_31 0 103 (by decide +kernel))))

theorem holds28_32 : Block.ok 17 data28_32 :=
  Block.pass (b := (Block.add (Block.part data29_28 3016 537) (Block.part data29_29 0 3417))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_28 3016 537 (by decide +kernel)) (Block.ok.part holds29_29 0 3417 (by decide +kernel)))

theorem holds28_31 : Block.ok 17 data28_31 :=
  Block.pass (b := (Block.add (Block.part data29_27 2588 966) (Block.part data29_28 0 3016))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_27 2588 966 (by decide +kernel)) (Block.ok.part holds29_28 0 3016 (by decide +kernel)))

theorem holds28_30 : Block.ok 17 data28_30 :=
  Block.pass (b := (Block.add (Block.part data29_26 2105 1449) (Block.part data29_27 0 2588))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_26 2105 1449 (by decide +kernel)) (Block.ok.part holds29_27 0 2588 (by decide +kernel)))

theorem holds28_29 : Block.ok 17 data28_29 :=
  Block.pass (b := (Block.add (Block.part data29_25 1854 1699) (Block.part data29_26 0 2105))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_25 1854 1699 (by decide +kernel)) (Block.ok.part holds29_26 0 2105 (by decide +kernel)))

theorem holds28_28 : Block.ok 17 data28_28 :=
  Block.pass (b := (Block.add (Block.part data29_24 1963 1591) (Block.part data29_25 0 1854))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_24 1963 1591 (by decide +kernel)) (Block.ok.part holds29_25 0 1854 (by decide +kernel)))

theorem holds28_27 : Block.ok 17 data28_27 :=
  Block.pass (b := (Block.add (Block.part data29_23 2395 1159) (Block.part data29_24 0 1963))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_23 2395 1159 (by decide +kernel)) (Block.ok.part holds29_24 0 1963 (by decide +kernel)))

theorem holds28_26 : Block.ok 17 data28_26 :=
  Block.pass (b := (Block.add (Block.part data29_22 3068 485) (Block.part data29_23 0 2395))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_22 3068 485 (by decide +kernel)) (Block.ok.part holds29_23 0 2395 (by decide +kernel)))

theorem holds28_25 : Block.ok 17 data28_25 :=
  Block.pass (b := (Block.part data29_22 158 2910)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_22 158 2910 (by decide +kernel))

theorem holds28_24 : Block.ok 17 data28_24 :=
  Block.pass (b := (Block.add (Block.part data29_21 616 2938) (Block.part data29_22 0 158))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_21 616 2938 (by decide +kernel)) (Block.ok.part holds29_22 0 158 (by decide +kernel)))

theorem holds28_23 : Block.ok 17 data28_23 :=
  Block.pass (b := (Block.add (Block.part data29_20 882 2672) (Block.part data29_21 0 616))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_20 882 2672 (by decide +kernel)) (Block.ok.part holds29_21 0 616 (by decide +kernel)))
