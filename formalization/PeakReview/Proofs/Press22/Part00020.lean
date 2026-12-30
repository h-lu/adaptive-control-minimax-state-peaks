module

public import PeakReview.Proofs.Press22.Part00013

/-! Terminal root 22. The kernel checks every transition on 169,080 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds36_43 : Block.ok 22 data36_43 :=
  Block.pass (b := (Block.add (Block.part data37_30 1064 2942) (Block.part data37_31 0 751))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_30 1064 2942 (by decide +kernel)) (Block.ok.part holds37_31 0 751 (by decide +kernel)))

theorem holds36_42 : Block.ok 22 data36_42 :=
  Block.pass (b := (Block.add (Block.part data37_29 1786 2220) (Block.part data37_30 0 1064))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_29 1786 2220 (by decide +kernel)) (Block.ok.part holds37_30 0 1064 (by decide +kernel)))

theorem holds36_41 : Block.ok 22 data36_41 :=
  Block.pass (b := (Block.add (Block.part data37_28 2475 1531) (Block.part data37_29 0 1786))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_28 2475 1531 (by decide +kernel)) (Block.ok.part holds37_29 0 1786 (by decide +kernel)))

theorem holds36_40 : Block.ok 22 data36_40 :=
  Block.pass (b := (Block.add (Block.part data37_27 2792 1214) (Block.part data37_28 0 2475))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_27 2792 1214 (by decide +kernel)) (Block.ok.part holds37_28 0 2475 (by decide +kernel)))

theorem holds36_39 : Block.ok 22 data36_39 :=
  Block.pass (b := (Block.add (Block.part data37_26 3092 914) (Block.part data37_27 0 2792))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_26 3092 914 (by decide +kernel)) (Block.ok.part holds37_27 0 2792 (by decide +kernel)))

theorem holds36_38 : Block.ok 22 data36_38 :=
  Block.pass (b := (Block.part data37_26 802 2290)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_26 802 2290 (by decide +kernel))

theorem holds36_37 : Block.ok 22 data36_37 :=
  Block.pass (b := (Block.add (Block.part data37_25 2753 1253) (Block.part data37_26 0 802))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_25 2753 1253 (by decide +kernel)) (Block.ok.part holds37_26 0 802 (by decide +kernel)))

theorem holds36_36 : Block.ok 22 data36_36 :=
  Block.pass (b := (Block.part data37_25 436 2317)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_25 436 2317 (by decide +kernel))

theorem holds36_35 : Block.ok 22 data36_35 :=
  Block.pass (b := (Block.add (Block.part data37_24 2134 1872) (Block.part data37_25 0 436))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_24 2134 1872 (by decide +kernel)) (Block.ok.part holds37_25 0 436 (by decide +kernel)))

theorem holds36_34 : Block.ok 22 data36_34 :=
  Block.pass (b := (Block.add (Block.part data37_23 3883 123) (Block.part data37_24 0 2134))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_23 3883 123 (by decide +kernel)) (Block.ok.part holds37_24 0 2134 (by decide +kernel)))

theorem holds36_33 : Block.ok 22 data36_33 :=
  Block.pass (b := (Block.part data37_23 1721 2162)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_23 1721 2162 (by decide +kernel))

theorem holds36_32 : Block.ok 22 data36_32 :=
  Block.pass (b := (Block.add (Block.part data37_22 3329 677) (Block.part data37_23 0 1721))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_22 3329 677 (by decide +kernel)) (Block.ok.part holds37_23 0 1721 (by decide +kernel)))

theorem holds36_31 : Block.ok 22 data36_31 :=
  Block.pass (b := (Block.part data37_22 432 2897)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_22 432 2897 (by decide +kernel))

theorem holds36_30 : Block.ok 22 data36_30 :=
  Block.pass (b := (Block.add (Block.part data37_21 1627 2379) (Block.part data37_22 0 432))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_21 1627 2379 (by decide +kernel)) (Block.ok.part holds37_22 0 432 (by decide +kernel)))

theorem holds36_29 : Block.ok 22 data36_29 :=
  Block.pass (b := (Block.add (Block.part data37_20 2700 1306) (Block.part data37_21 0 1627))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_20 2700 1306 (by decide +kernel)) (Block.ok.part holds37_21 0 1627 (by decide +kernel)))

theorem holds36_28 : Block.ok 22 data36_28 :=
  Block.pass (b := (Block.add (Block.part data37_19 3734 272) (Block.part data37_20 0 2700))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_19 3734 272 (by decide +kernel)) (Block.ok.part holds37_20 0 2700 (by decide +kernel)))

theorem holds36_27 : Block.ok 22 data36_27 :=
  Block.pass (b := (Block.part data37_19 800 2934)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_19 800 2934 (by decide +kernel))

theorem holds36_26 : Block.ok 22 data36_26 :=
  Block.pass (b := (Block.add (Block.part data37_18 1916 2090) (Block.part data37_19 0 800))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_18 1916 2090 (by decide +kernel)) (Block.ok.part holds37_19 0 800 (by decide +kernel)))

theorem holds36_25 : Block.ok 22 data36_25 :=
  Block.pass (b := (Block.add (Block.part data37_17 2997 1009) (Block.part data37_18 0 1916))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_17 2997 1009 (by decide +kernel)) (Block.ok.part holds37_18 0 1916 (by decide +kernel)))

theorem holds36_24 : Block.ok 22 data36_24 :=
  Block.pass (b := (Block.part data37_17 425 2572)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_17 425 2572 (by decide +kernel))

theorem holds36_23 : Block.ok 22 data36_23 :=
  Block.pass (b := (Block.add (Block.part data37_16 1625 2381) (Block.part data37_17 0 425))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_16 1625 2381 (by decide +kernel)) (Block.ok.part holds37_17 0 425 (by decide +kernel)))

theorem holds36_22 : Block.ok 22 data36_22 :=
  Block.pass (b := (Block.add (Block.part data37_15 2820 1186) (Block.part data37_16 0 1625))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_15 2820 1186 (by decide +kernel)) (Block.ok.part holds37_16 0 1625 (by decide +kernel)))

theorem holds36_21 : Block.ok 22 data36_21 :=
  Block.pass (b := (Block.add (Block.part data37_14 3891 115) (Block.part data37_15 0 2820))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_14 3891 115 (by decide +kernel)) (Block.ok.part holds37_15 0 2820 (by decide +kernel)))

theorem holds36_20 : Block.ok 22 data36_20 :=
  Block.pass (b := (Block.part data37_14 917 2974)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_14 917 2974 (by decide +kernel))

theorem holds36_19 : Block.ok 22 data36_19 :=
  Block.pass (b := (Block.add (Block.part data37_13 1822 2184) (Block.part data37_14 0 917))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_13 1822 2184 (by decide +kernel)) (Block.ok.part holds37_14 0 917 (by decide +kernel)))

theorem holds36_18 : Block.ok 22 data36_18 :=
  Block.pass (b := (Block.add (Block.part data37_12 2580 1426) (Block.part data37_13 0 1822))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_12 2580 1426 (by decide +kernel)) (Block.ok.part holds37_13 0 1822 (by decide +kernel)))

theorem holds36_17 : Block.ok 22 data36_17 :=
  Block.pass (b := (Block.add (Block.part data37_11 3549 457) (Block.part data37_12 0 2580))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_11 3549 457 (by decide +kernel)) (Block.ok.part holds37_12 0 2580 (by decide +kernel)))

theorem holds36_16 : Block.ok 22 data36_16 :=
  Block.pass (b := (Block.part data37_11 694 2855)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_11 694 2855 (by decide +kernel))

theorem holds36_15 : Block.ok 22 data36_15 :=
  Block.pass (b := (Block.add (Block.part data37_10 2034 1972) (Block.part data37_11 0 694))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_10 2034 1972 (by decide +kernel)) (Block.ok.part holds37_11 0 694 (by decide +kernel)))

theorem holds36_14 : Block.ok 22 data36_14 :=
  Block.pass (b := (Block.add (Block.part data37_9 3502 504) (Block.part data37_10 0 2034))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_9 3502 504 (by decide +kernel)) (Block.ok.part holds37_10 0 2034 (by decide +kernel)))

theorem holds36_13 : Block.ok 22 data36_13 :=
  Block.pass (b := (Block.part data37_9 855 2647)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_9 855 2647 (by decide +kernel))

theorem holds36_12 : Block.ok 22 data36_12 :=
  Block.pass (b := (Block.add (Block.part data37_8 1979 2027) (Block.part data37_9 0 855))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_8 1979 2027 (by decide +kernel)) (Block.ok.part holds37_9 0 855 (by decide +kernel)))

theorem holds36_11 : Block.ok 22 data36_11 :=
  Block.pass (b := (Block.add (Block.part data37_7 2968 1038) (Block.part data37_8 0 1979))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_7 2968 1038 (by decide +kernel)) (Block.ok.part holds37_8 0 1979 (by decide +kernel)))

theorem holds36_10 : Block.ok 22 data36_10 :=
  Block.pass (b := (Block.add (Block.part data37_6 3947 59) (Block.part data37_7 0 2968))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_6 3947 59 (by decide +kernel)) (Block.ok.part holds37_7 0 2968 (by decide +kernel)))

theorem holds36_9 : Block.ok 22 data36_9 :=
  Block.pass (b := (Block.part data37_6 910 3037)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_6 910 3037 (by decide +kernel))

theorem holds36_8 : Block.ok 22 data36_8 :=
  Block.pass (b := (Block.add (Block.part data37_5 1957 2049) (Block.part data37_6 0 910))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_5 1957 2049 (by decide +kernel)) (Block.ok.part holds37_6 0 910 (by decide +kernel)))

theorem holds36_7 : Block.ok 22 data36_7 :=
  Block.pass (b := (Block.add (Block.part data37_4 3195 811) (Block.part data37_5 0 1957))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_4 3195 811 (by decide +kernel)) (Block.ok.part holds37_5 0 1957 (by decide +kernel)))

theorem holds36_6 : Block.ok 22 data36_6 :=
  Block.pass (b := (Block.part data37_4 129 3066)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_4 129 3066 (by decide +kernel))

theorem holds36_5 : Block.ok 22 data36_5 :=
  Block.pass (b := (Block.add (Block.part data37_3 1281 2725) (Block.part data37_4 0 129))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_3 1281 2725 (by decide +kernel)) (Block.ok.part holds37_4 0 129 (by decide +kernel)))

theorem holds36_4 : Block.ok 22 data36_4 :=
  Block.pass (b := (Block.add (Block.part data37_2 2568 1438) (Block.part data37_3 0 1281))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_2 2568 1438 (by decide +kernel)) (Block.ok.part holds37_3 0 1281 (by decide +kernel)))

theorem holds36_3 : Block.ok 22 data36_3 :=
  Block.pass (b := (Block.add (Block.part data37_1 3998 8) (Block.part data37_2 0 2568))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_1 3998 8 (by decide +kernel)) (Block.ok.part holds37_2 0 2568 (by decide +kernel)))

theorem holds36_2 : Block.ok 22 data36_2 :=
  Block.pass (b := (Block.part data37_1 1382 2616)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_1 1382 2616 (by decide +kernel))
