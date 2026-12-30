module

public import PeakReview.Proofs.Edge16S080.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,381 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S000.data0_2 2617 1313) (Block.part Edge16S080S000.data0_3 0 2424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S000.holds0_2 2617 1313 (by decide +kernel)) (Block.ok.part Edge16S080S000.holds0_3 0 2424 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S000.data0_1 2917 1012) (Block.part Edge16S080S000.data0_2 0 2617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S000.holds0_1 2917 1012 (by decide +kernel)) (Block.ok.part Edge16S080S000.holds0_2 0 2617 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S000.data0_0 3165 764) (Block.part Edge16S080S000.data0_1 0 2917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S000.holds0_0 3165 764 (by decide +kernel)) (Block.ok.part Edge16S080S000.holds0_1 0 2917 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part Edge16S080S000.data0_0 0 3165)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S080S000.holds0_0 0 3165 (by decide +kernel))

theorem holds23_41 : Block.ok 16 data23_41 :=
  Block.pass (b := (Block.add (Block.part data24_44 3523 461) data24_45)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_44 3523 461 (by decide +kernel)) holds24_45)

theorem holds23_40 : Block.ok 16 data23_40 :=
  Block.pass (b := (Block.add (Block.part data24_43 3200 784) (Block.part data24_44 0 3523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_43 3200 784 (by decide +kernel)) (Block.ok.part holds24_44 0 3523 (by decide +kernel)))

theorem holds23_39 : Block.ok 16 data23_39 :=
  Block.pass (b := (Block.add (Block.part data24_42 2687 1298) (Block.part data24_43 0 3200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_42 2687 1298 (by decide +kernel)) (Block.ok.part holds24_43 0 3200 (by decide +kernel)))

theorem holds23_38 : Block.ok 16 data23_38 :=
  Block.pass (b := (Block.add (Block.part data24_41 2145 1839) (Block.part data24_42 0 2687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_41 2145 1839 (by decide +kernel)) (Block.ok.part holds24_42 0 2687 (by decide +kernel)))

theorem holds23_37 : Block.ok 16 data23_37 :=
  Block.pass (b := (Block.add (Block.part data24_40 1731 2253) (Block.part data24_41 0 2145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_40 1731 2253 (by decide +kernel)) (Block.ok.part holds24_41 0 2145 (by decide +kernel)))

theorem holds23_36 : Block.ok 16 data23_36 :=
  Block.pass (b := (Block.add (Block.part data24_39 1300 2684) (Block.part data24_40 0 1731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_39 1300 2684 (by decide +kernel)) (Block.ok.part holds24_40 0 1731 (by decide +kernel)))

theorem holds23_35 : Block.ok 16 data23_35 :=
  Block.pass (b := (Block.add (Block.part data24_38 917 3068) (Block.part data24_39 0 1300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_38 917 3068 (by decide +kernel)) (Block.ok.part holds24_39 0 1300 (by decide +kernel)))

theorem holds23_34 : Block.ok 16 data23_34 :=
  Block.pass (b := (Block.add (Block.part data24_37 440 3544) (Block.part data24_38 0 917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_37 440 3544 (by decide +kernel)) (Block.ok.part holds24_38 0 917 (by decide +kernel)))

theorem holds23_33 : Block.ok 16 data23_33 :=
  Block.pass (b := (Block.add (Block.part data24_35 3919 65) (Block.add data24_36 (Block.part data24_37 0 440)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_35 3919 65 (by decide +kernel)) (Block.ok.add holds24_36 (Block.ok.part holds24_37 0 440 (by decide +kernel))))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.add (Block.part data24_34 3351 634) (Block.part data24_35 0 3919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_34 3351 634 (by decide +kernel)) (Block.ok.part holds24_35 0 3919 (by decide +kernel)))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part data24_33 2755 1229) (Block.part data24_34 0 3351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_33 2755 1229 (by decide +kernel)) (Block.ok.part holds24_34 0 3351 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part data24_32 2087 1897) (Block.part data24_33 0 2755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_32 2087 1897 (by decide +kernel)) (Block.ok.part holds24_33 0 2755 (by decide +kernel)))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part data24_31 1357 2627) (Block.part data24_32 0 2087))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_31 1357 2627 (by decide +kernel)) (Block.ok.part holds24_32 0 2087 (by decide +kernel)))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part data24_30 712 3273) (Block.part data24_31 0 1357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_30 712 3273 (by decide +kernel)) (Block.ok.part holds24_31 0 1357 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_29 165 3819) (Block.part data24_30 0 712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_29 165 3819 (by decide +kernel)) (Block.ok.part holds24_30 0 712 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part data24_27 3692 292) (Block.add data24_28 (Block.part data24_29 0 165)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_27 3692 292 (by decide +kernel)) (Block.ok.add holds24_28 (Block.ok.part holds24_29 0 165 (by decide +kernel))))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_26 3283 702) (Block.part data24_27 0 3692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_26 3283 702 (by decide +kernel)) (Block.ok.part holds24_27 0 3692 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_25 2741 1243) (Block.part data24_26 0 3283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 2741 1243 (by decide +kernel)) (Block.ok.part holds24_26 0 3283 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_24 2070 1914) (Block.part data24_25 0 2741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 2070 1914 (by decide +kernel)) (Block.ok.part holds24_25 0 2741 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_23 1444 2540) (Block.part data24_24 0 2070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 1444 2540 (by decide +kernel)) (Block.ok.part holds24_24 0 2070 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_22 791 3194) (Block.part data24_23 0 1444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 791 3194 (by decide +kernel)) (Block.ok.part holds24_23 0 1444 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_21 157 3827) (Block.part data24_22 0 791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 157 3827 (by decide +kernel)) (Block.ok.part holds24_22 0 791 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_19 3516 469) (Block.add data24_20 (Block.part data24_21 0 157)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 3516 469 (by decide +kernel)) (Block.ok.add holds24_20 (Block.ok.part holds24_21 0 157 (by decide +kernel))))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_18 2993 991) (Block.part data24_19 0 3516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 2993 991 (by decide +kernel)) (Block.ok.part holds24_19 0 3516 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_17 2575 1409) (Block.part data24_18 0 2993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 2575 1409 (by decide +kernel)) (Block.ok.part holds24_18 0 2993 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_16 2312 1672) (Block.part data24_17 0 2575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 2312 1672 (by decide +kernel)) (Block.ok.part holds24_17 0 2575 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_15 1842 2143) (Block.part data24_16 0 2312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 1842 2143 (by decide +kernel)) (Block.ok.part holds24_16 0 2312 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_14 1212 2772) (Block.part data24_15 0 1842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 1212 2772 (by decide +kernel)) (Block.ok.part holds24_15 0 1842 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_13 625 3359) (Block.part data24_14 0 1212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 625 3359 (by decide +kernel)) (Block.ok.part holds24_14 0 1212 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_11 3925 60) (Block.add data24_12 (Block.part data24_13 0 625)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 3925 60 (by decide +kernel)) (Block.ok.add holds24_12 (Block.ok.part holds24_13 0 625 (by decide +kernel))))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_10 3413 571) (Block.part data24_11 0 3925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 3413 571 (by decide +kernel)) (Block.ok.part holds24_11 0 3925 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_9 2927 1057) (Block.part data24_10 0 3413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 2927 1057 (by decide +kernel)) (Block.ok.part holds24_10 0 3413 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_8 2529 1455) (Block.part data24_9 0 2927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 2529 1455 (by decide +kernel)) (Block.ok.part holds24_9 0 2927 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_7 2485 1500) (Block.part data24_8 0 2529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 2485 1500 (by decide +kernel)) (Block.ok.part holds24_8 0 2529 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_6 2353 1631) (Block.part data24_7 0 2485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 2353 1631 (by decide +kernel)) (Block.ok.part holds24_7 0 2485 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_5 2329 1655) (Block.part data24_6 0 2353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 2329 1655 (by decide +kernel)) (Block.ok.part holds24_6 0 2353 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_4 2339 1645) (Block.part data24_5 0 2329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 2339 1645 (by decide +kernel)) (Block.ok.part holds24_5 0 2329 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 2443 1542) (Block.part data24_4 0 2339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 2443 1542 (by decide +kernel)) (Block.ok.part holds24_4 0 2339 (by decide +kernel)))
