module

public import PeakReview.Proofs.Edge16S021.Part00020

/-! Terminal root 16. The kernel checks every transition on 166,195 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S021
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part data24_27 1751 2272) (Block.part data24_28 0 1776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_27 1751 2272 (by decide +kernel)) (Block.ok.part holds24_28 0 1776 (by decide +kernel)))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part data24_26 1642 2381) (Block.part data24_27 0 1751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_26 1642 2381 (by decide +kernel)) (Block.ok.part holds24_27 0 1751 (by decide +kernel)))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part data24_25 1439 2585) (Block.part data24_26 0 1642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 1439 2585 (by decide +kernel)) (Block.ok.part holds24_26 0 1642 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_24 1382 2641) (Block.part data24_25 0 1439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 1382 2641 (by decide +kernel)) (Block.ok.part holds24_25 0 1439 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part data24_23 1259 2764) (Block.part data24_24 0 1382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 1259 2764 (by decide +kernel)) (Block.ok.part holds24_24 0 1382 (by decide +kernel)))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_22 1017 3006) (Block.part data24_23 0 1259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 1017 3006 (by decide +kernel)) (Block.ok.part holds24_23 0 1259 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_21 1002 3021) (Block.part data24_22 0 1017))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 1002 3021 (by decide +kernel)) (Block.ok.part holds24_22 0 1017 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_20 1048 2975) (Block.part data24_21 0 1002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 1048 2975 (by decide +kernel)) (Block.ok.part holds24_21 0 1002 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_19 1188 2835) (Block.part data24_20 0 1048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 1188 2835 (by decide +kernel)) (Block.ok.part holds24_20 0 1048 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_18 1205 2818) (Block.part data24_19 0 1188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 1205 2818 (by decide +kernel)) (Block.ok.part holds24_19 0 1188 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_17 1351 2672) (Block.part data24_18 0 1205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 1351 2672 (by decide +kernel)) (Block.ok.part holds24_18 0 1205 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_16 1471 2553) (Block.part data24_17 0 1351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 1471 2553 (by decide +kernel)) (Block.ok.part holds24_17 0 1351 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_15 1637 2386) (Block.part data24_16 0 1471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 1637 2386 (by decide +kernel)) (Block.ok.part holds24_16 0 1471 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_14 1905 2118) (Block.part data24_15 0 1637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 1905 2118 (by decide +kernel)) (Block.ok.part holds24_15 0 1637 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_13 2067 1956) (Block.part data24_14 0 1905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 2067 1956 (by decide +kernel)) (Block.ok.part holds24_14 0 1905 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_12 2163 1860) (Block.part data24_13 0 2067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 2163 1860 (by decide +kernel)) (Block.ok.part holds24_13 0 2067 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_11 2266 1757) (Block.part data24_12 0 2163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 2266 1757 (by decide +kernel)) (Block.ok.part holds24_12 0 2163 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_10 2563 1460) (Block.part data24_11 0 2266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 2563 1460 (by decide +kernel)) (Block.ok.part holds24_11 0 2266 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_9 3092 931) (Block.part data24_10 0 2563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 3092 931 (by decide +kernel)) (Block.ok.part holds24_10 0 2563 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_8 3743 281) (Block.part data24_9 0 3092))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 3743 281 (by decide +kernel)) (Block.ok.part holds24_9 0 3092 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.part data24_8 502 3241)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_8 502 3241 (by decide +kernel))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_7 1165 2858) (Block.part data24_8 0 502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 1165 2858 (by decide +kernel)) (Block.ok.part holds24_8 0 502 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_6 1767 2256) (Block.part data24_7 0 1165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 1767 2256 (by decide +kernel)) (Block.ok.part holds24_7 0 1165 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_5 2382 1641) (Block.part data24_6 0 1767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 2382 1641 (by decide +kernel)) (Block.ok.part holds24_6 0 1767 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_4 3111 912) (Block.part data24_5 0 2382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 3111 912 (by decide +kernel)) (Block.ok.part holds24_5 0 2382 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_3 3748 275) (Block.part data24_4 0 3111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 3748 275 (by decide +kernel)) (Block.ok.part holds24_4 0 3111 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.part data24_3 346 3402)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_3 346 3402 (by decide +kernel))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 1101 2922) (Block.part data24_3 0 346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1101 2922 (by decide +kernel)) (Block.ok.part holds24_3 0 346 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 1889 2134) (Block.part data24_2 0 1101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 1889 2134 (by decide +kernel)) (Block.ok.part holds24_2 0 1101 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2916 1107) (Block.part data24_1 0 1889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2916 1107 (by decide +kernel)) (Block.ok.part holds24_1 0 1889 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2916)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2916 (by decide +kernel))

theorem holds22_44 : Block.ok 16 data22_44 :=
  Block.pass (b := (Block.part data23_43 273 3673)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_43 273 3673 (by decide +kernel))

theorem holds22_43 : Block.ok 16 data22_43 :=
  Block.pass (b := (Block.add (Block.part data23_42 371 3575) (Block.part data23_43 0 273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_42 371 3575 (by decide +kernel)) (Block.ok.part holds23_43 0 273 (by decide +kernel)))

theorem holds22_42 : Block.ok 16 data22_42 :=
  Block.pass (b := (Block.add (Block.part data23_41 296 3650) (Block.part data23_42 0 371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_41 296 3650 (by decide +kernel)) (Block.ok.part holds23_42 0 371 (by decide +kernel)))

theorem holds22_41 : Block.ok 16 data22_41 :=
  Block.pass (b := (Block.add (Block.part data23_40 192 3754) (Block.part data23_41 0 296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_40 192 3754 (by decide +kernel)) (Block.ok.part holds23_41 0 296 (by decide +kernel)))

theorem holds22_40 : Block.ok 16 data22_40 :=
  Block.pass (b := (Block.add (Block.part data23_38 3938 7) (Block.add data23_39 (Block.part data23_40 0 192)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_38 3938 7 (by decide +kernel)) (Block.ok.add holds23_39 (Block.ok.part holds23_40 0 192 (by decide +kernel))))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.add (Block.part data23_37 3705 241) (Block.part data23_38 0 3938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_37 3705 241 (by decide +kernel)) (Block.ok.part holds23_38 0 3938 (by decide +kernel)))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part data23_36 3539 407) (Block.part data23_37 0 3705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_36 3539 407 (by decide +kernel)) (Block.ok.part holds23_37 0 3705 (by decide +kernel)))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part data23_35 3525 421) (Block.part data23_36 0 3539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_35 3525 421 (by decide +kernel)) (Block.ok.part holds23_36 0 3539 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part data23_34 3503 443) (Block.part data23_35 0 3525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_34 3503 443 (by decide +kernel)) (Block.ok.part holds23_35 0 3525 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part data23_33 3496 449) (Block.part data23_34 0 3503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_33 3496 449 (by decide +kernel)) (Block.ok.part holds23_34 0 3503 (by decide +kernel)))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_32 3548 398) (Block.part data23_33 0 3496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_32 3548 398 (by decide +kernel)) (Block.ok.part holds23_33 0 3496 (by decide +kernel)))
