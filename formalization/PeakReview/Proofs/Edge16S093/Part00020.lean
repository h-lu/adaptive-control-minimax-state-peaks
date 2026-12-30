module

public import PeakReview.Proofs.Edge16S093.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,150 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S093
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_32 : Block.ok 16 data25_32 :=
  Block.pass (b := (Block.add (Block.part data26_28 3263 735) (Block.part data26_29 0 3522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_28 3263 735 (by decide +kernel)) (Block.ok.part holds26_29 0 3522 (by decide +kernel)))

theorem holds25_31 : Block.ok 16 data25_31 :=
  Block.pass (b := (Block.add (Block.part data26_27 2862 1136) (Block.part data26_28 0 3263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_27 2862 1136 (by decide +kernel)) (Block.ok.part holds26_28 0 3263 (by decide +kernel)))

theorem holds25_30 : Block.ok 16 data25_30 :=
  Block.pass (b := (Block.add (Block.part data26_26 2575 1423) (Block.part data26_27 0 2862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_26 2575 1423 (by decide +kernel)) (Block.ok.part holds26_27 0 2862 (by decide +kernel)))

theorem holds25_29 : Block.ok 16 data25_29 :=
  Block.pass (b := (Block.add (Block.part data26_25 2444 1554) (Block.part data26_26 0 2575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_25 2444 1554 (by decide +kernel)) (Block.ok.part holds26_26 0 2575 (by decide +kernel)))

theorem holds25_28 : Block.ok 16 data25_28 :=
  Block.pass (b := (Block.add (Block.part data26_24 2327 1671) (Block.part data26_25 0 2444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_24 2327 1671 (by decide +kernel)) (Block.ok.part holds26_25 0 2444 (by decide +kernel)))

theorem holds25_27 : Block.ok 16 data25_27 :=
  Block.pass (b := (Block.add (Block.part data26_23 2153 1845) (Block.part data26_24 0 2327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_23 2153 1845 (by decide +kernel)) (Block.ok.part holds26_24 0 2327 (by decide +kernel)))

theorem holds25_26 : Block.ok 16 data25_26 :=
  Block.pass (b := (Block.add (Block.part data26_22 2076 1922) (Block.part data26_23 0 2153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_22 2076 1922 (by decide +kernel)) (Block.ok.part holds26_23 0 2153 (by decide +kernel)))

theorem holds25_25 : Block.ok 16 data25_25 :=
  Block.pass (b := (Block.add (Block.part data26_21 1914 2084) (Block.part data26_22 0 2076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_21 1914 2084 (by decide +kernel)) (Block.ok.part holds26_22 0 2076 (by decide +kernel)))

theorem holds25_24 : Block.ok 16 data25_24 :=
  Block.pass (b := (Block.add (Block.part data26_20 1748 2251) (Block.part data26_21 0 1914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_20 1748 2251 (by decide +kernel)) (Block.ok.part holds26_21 0 1914 (by decide +kernel)))

theorem holds25_23 : Block.ok 16 data25_23 :=
  Block.pass (b := (Block.add (Block.part data26_19 1599 2399) (Block.part data26_20 0 1748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_19 1599 2399 (by decide +kernel)) (Block.ok.part holds26_20 0 1748 (by decide +kernel)))

theorem holds25_22 : Block.ok 16 data25_22 :=
  Block.pass (b := (Block.add (Block.part data26_18 1491 2507) (Block.part data26_19 0 1599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_18 1491 2507 (by decide +kernel)) (Block.ok.part holds26_19 0 1599 (by decide +kernel)))

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.add (Block.part data26_17 1601 2397) (Block.part data26_18 0 1491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_17 1601 2397 (by decide +kernel)) (Block.ok.part holds26_18 0 1491 (by decide +kernel)))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.add (Block.part data26_16 1774 2224) (Block.part data26_17 0 1601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_16 1774 2224 (by decide +kernel)) (Block.ok.part holds26_17 0 1601 (by decide +kernel)))

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part data26_15 2029 1969) (Block.part data26_16 0 1774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_15 2029 1969 (by decide +kernel)) (Block.ok.part holds26_16 0 1774 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.add (Block.part data26_14 2332 1666) (Block.part data26_15 0 2029))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_14 2332 1666 (by decide +kernel)) (Block.ok.part holds26_15 0 2029 (by decide +kernel)))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.add (Block.part data26_13 2841 1157) (Block.part data26_14 0 2332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_13 2841 1157 (by decide +kernel)) (Block.ok.part holds26_14 0 2332 (by decide +kernel)))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.add (Block.part data26_12 3527 471) (Block.part data26_13 0 2841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_12 3527 471 (by decide +kernel)) (Block.ok.part holds26_13 0 2841 (by decide +kernel)))

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.part data26_12 243 3284)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_12 243 3284 (by decide +kernel))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.add (Block.part data26_11 1213 2785) (Block.part data26_12 0 243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_11 1213 2785 (by decide +kernel)) (Block.ok.part holds26_12 0 243 (by decide +kernel)))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.add (Block.part data26_10 1943 2056) (Block.part data26_11 0 1213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_10 1943 2056 (by decide +kernel)) (Block.ok.part holds26_11 0 1213 (by decide +kernel)))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_9 2474 1524) (Block.part data26_10 0 1943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_9 2474 1524 (by decide +kernel)) (Block.ok.part holds26_10 0 1943 (by decide +kernel)))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.add (Block.part data26_8 3115 883) (Block.part data26_9 0 2474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_8 3115 883 (by decide +kernel)) (Block.ok.part holds26_9 0 2474 (by decide +kernel)))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.add (Block.part data26_7 3664 334) (Block.part data26_8 0 3115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 3664 334 (by decide +kernel)) (Block.ok.part holds26_8 0 3115 (by decide +kernel)))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.part data26_7 259 3405)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_7 259 3405 (by decide +kernel))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_6 841 3157) (Block.part data26_7 0 259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 841 3157 (by decide +kernel)) (Block.ok.part holds26_7 0 259 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_5 1656 2342) (Block.part data26_6 0 841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 1656 2342 (by decide +kernel)) (Block.ok.part holds26_6 0 841 (by decide +kernel)))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_4 2520 1478) (Block.part data26_5 0 1656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 2520 1478 (by decide +kernel)) (Block.ok.part holds26_5 0 1656 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_3 3259 739) (Block.part data26_4 0 2520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 3259 739 (by decide +kernel)) (Block.ok.part holds26_4 0 2520 (by decide +kernel)))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.part data26_3 65 3194)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_3 65 3194 (by decide +kernel))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_2 709 3289) (Block.part data26_3 0 65))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 709 3289 (by decide +kernel)) (Block.ok.part holds26_3 0 65 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_1 1377 2621) (Block.part data26_2 0 709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 1377 2621 (by decide +kernel)) (Block.ok.part holds26_2 0 709 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 2495 1503) (Block.part data26_1 0 1377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 2495 1503 (by decide +kernel)) (Block.ok.part holds26_1 0 1377 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 2495)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 2495 (by decide +kernel))

theorem holds24_40 : Block.ok 16 data24_40 :=
  Block.pass (b := (Block.add (Block.part data25_41 3028 964) data25_42)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_41 3028 964 (by decide +kernel)) holds25_42)

theorem holds24_39 : Block.ok 16 data24_39 :=
  Block.pass (b := (Block.add (Block.part data25_40 2023 1968) (Block.part data25_41 0 3028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_40 2023 1968 (by decide +kernel)) (Block.ok.part holds25_41 0 3028 (by decide +kernel)))

theorem holds24_38 : Block.ok 16 data24_38 :=
  Block.pass (b := (Block.add (Block.part data25_39 927 3065) (Block.part data25_40 0 2023))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_39 927 3065 (by decide +kernel)) (Block.ok.part holds25_40 0 2023 (by decide +kernel)))

theorem holds24_37 : Block.ok 16 data24_37 :=
  Block.pass (b := (Block.add (Block.part data25_37 3979 12) (Block.add data25_38 (Block.part data25_39 0 927)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_37 3979 12 (by decide +kernel)) (Block.ok.add holds25_38 (Block.ok.part holds25_39 0 927 (by decide +kernel))))

theorem holds24_36 : Block.ok 16 data24_36 :=
  Block.pass (b := (Block.add (Block.part data25_36 3084 908) (Block.part data25_37 0 3979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_36 3084 908 (by decide +kernel)) (Block.ok.part holds25_37 0 3979 (by decide +kernel)))

theorem holds24_35 : Block.ok 16 data24_35 :=
  Block.pass (b := (Block.add (Block.part data25_35 2141 1851) (Block.part data25_36 0 3084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_35 2141 1851 (by decide +kernel)) (Block.ok.part holds25_36 0 3084 (by decide +kernel)))

theorem holds24_34 : Block.ok 16 data24_34 :=
  Block.pass (b := (Block.add (Block.part data25_34 1286 2705) (Block.part data25_35 0 2141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_34 1286 2705 (by decide +kernel)) (Block.ok.part holds25_35 0 2141 (by decide +kernel)))

theorem holds24_33 : Block.ok 16 data24_33 :=
  Block.pass (b := (Block.add (Block.part data25_33 231 3761) (Block.part data25_34 0 1286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_33 231 3761 (by decide +kernel)) (Block.ok.part holds25_34 0 1286 (by decide +kernel)))

theorem holds24_32 : Block.ok 16 data24_32 :=
  Block.pass (b := (Block.add (Block.part data25_31 3455 537) (Block.add data25_32 (Block.part data25_33 0 231)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_31 3455 537 (by decide +kernel)) (Block.ok.add holds25_32 (Block.ok.part holds25_33 0 231 (by decide +kernel))))
